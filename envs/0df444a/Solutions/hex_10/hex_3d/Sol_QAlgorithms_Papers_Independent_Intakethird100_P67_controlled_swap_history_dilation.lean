-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakethird100.P67.controlled_swap_history_dilation
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-17T05:18:52.643296+00:00
-- url     : https://prove2.me/submissions/1d56ee0a-f754-4547-90c0-31eb92254408
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_34.hex_49.Thm_QAlgorithms_Papers_Independent_Intakethird100_P67_register_pulse_history
import Definitions.hex_c6.hex_01.Def_QAlgorithms_Papers_Independent_Intakethird100_P67
open QAlgorithms Matrix QAlgorithms.Papers.Independent.Intakethird100.P67
open scoped Kronecker ComplexConjugate
noncomputable section
namespace PulseCompiler
variable {n N : ℕ}
abbrev Wires (n N : ℕ) := (Bool ⊕ (Fin n × Bool)) ↪ Fin N
abbrev Mat (N : ℕ) := Matrix (Qubits N) (Qubits N) ℂ
def pm (f : Qubits N → Qubits N) : Mat N := Matrix.of fun x y => if x = f y then 1 else 0
lemma pm_mul (f g : Qubits N → Qubits N) : pm f * pm g = pm (f ∘ g) := by
  ext x y
  simp [pm,Matrix.mul_apply]
lemma pm_id : pm (N:=N) id = 1 := by ext; simp [pm,Matrix.one_apply]
def ev (l : List (ElementaryGate N)) : Mat N :=
  (l.map elementaryMatrix).foldl (fun V G => G * V) 1
lemma fold_aux (l : List (Mat N)) (X : Mat N) :
    l.foldl (fun V G => G * V) X = l.foldl (fun V G => G * V) 1 * X := by
  induction l generalizing X with
  | nil => simp
  | cons g l ih => simp only [List.foldl_cons,mul_one]; rw [ih (g*X),ih g,mul_assoc]
lemma ev_app (l k : List (ElementaryGate N)) : ev (l++k) = ev k * ev l := by
  unfold ev
  rw [List.map_append,List.foldl_append,fold_aux]
@[simp] lemma ev_one (g : ElementaryGate N) : ev [g] = elementaryMatrix g := by simp [ev]
variable (w : Wires n N)
def slots (i : Fin n) : Fin 4 ↪ Fin N where
  toFun j := w (![Sum.inl false,.inl true,.inr (i,false),.inr (i,true)] j)
  inj' := by
    intro x y h
    apply w.injective at h
    fin_cases x <;> fin_cases y <;> simp at h ⊢
def bit (i : Fin n) (y : Qubits N) : Qubits N :=
  if y (w (.inl false)) && y (w (.inl true)) then
    Function.update (Function.update y (w (.inr (i,false))) (y (w (.inr (i,true)))))
      (w (.inr (i,true))) (y (w (.inr (i,false)))) else y
def chain : List (Fin n) → Qubits N → Qubits N
  | [] => id
  | i::l => chain l ∘ bit w i
def gates (l : List (Fin n)) := l.map fun i => ElementaryGate.ccswap (slots w i)
lemma chain_ev (l : List (Fin n)) : ev (gates w l) = pm (chain w l) := by
  induction l with
  | nil => exact pm_id.symm
  | cons i l ih =>
    change ev ([ElementaryGate.ccswap (slots w i)] ++ gates w l) = _
    rw [ev_app,ev_one,ih,show elementaryMatrix (.ccswap (slots w i)) = pm (bit w i) from rfl,pm_mul]
    rfl
@[simp] lemma chain_ctrl (l : List (Fin n)) (y : Qubits N) (b : Bool) :
    chain w l y (w (.inl b)) = y (w (.inl b)) := by
  induction l generalizing y with
  | nil => rfl
  | cons i l ih =>
    simp only [chain,Function.comp_apply,ih]
    unfold bit
    split <;> simp [w.injective.eq_iff]
lemma chain_off (l : List (Fin n)) (y : Qubits N) (q : Fin N) (hq : q ∉ Set.range w) :
    chain w l y q = y q := by
  have ne (a) : q ≠ w a := fun h => hq ⟨a,h.symm⟩
  induction l generalizing y with
  | nil => rfl
  | cons i l ih =>
    simp only [chain,Function.comp_apply,ih]
    unfold bit
    split <;> simp [ne]
lemma chain_data (l : List (Fin n)) (hl : l.Nodup) (y : Qubits N) (j : Fin n) (b : Bool) :
    chain w l y (w (.inr (j,b))) =
      if j ∈ l ∧ y (w (.inl false)) = true ∧ y (w (.inl true)) = true
      then y (w (.inr (j,!b))) else y (w (.inr (j,b))) := by
  induction l generalizing y with
  | nil => simp [chain]
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hl
    simp only [chain,Function.comp_apply,ih hl]
    by_cases e : j = i
    · subst j
      cases b <;> simp [hi,bit,ite_apply,w.injective.eq_iff]
    unfold bit
    split <;> simp_all [w.injective.eq_iff]
def flipAt (q : Fin N) (y : Qubits N) := Function.update y q (!(y q))
def Spec (p : Qubits N → Qubits N) : Prop :=
  ∀ y, p y (w (.inl false)) = !(y (w (.inl false))) ∧
    p y (w (.inl true)) = y (w (.inl true)) ∧
    (∀ i b, p y (w (.inr (i,b))) = if y (w (.inl true)) then
      y (w (.inr (i,!b))) else y (w (.inr (i,b)))) ∧
    (∀ q, q ∉ Set.range w → p y q = y q)
abbrev allBits (n : ℕ) := (Finset.univ : Finset (Fin n)).toList
lemma sandwich (p : Qubits N → Qubits N) (hp : Spec w p) :
    let d := chain w (allBits n)
    d ∘ d = id ∧ d ∘ flipAt (w (.inl false)) ∘ d = p := by
  intro d
  suffices h : ∀ y q, d (d y) q = y q ∧ d (flipAt (w (.inl false)) (d y)) q = p y q from
    ⟨funext fun y => funext fun q => (h y q).1,funext fun y => funext fun q => (h y q).2⟩
  intro y q
  obtain ⟨ha,hc,hd,ho⟩ := hp y
  unfold d
  by_cases h : q ∈ Set.range w
  · obtain ⟨b,rfl⟩ := h
    rcases b with (b|⟨i,b⟩)
    · cases b <;> simp [flipAt,w.injective.eq_iff,ha,hc]
    cases b <;> cases e : y (w (.inl false)) <;> cases f : y (w (.inl true)) <;>
      simp [chain_data w _ (Finset.nodup_toList _),allBits,hd,flipAt,w.injective.eq_iff,e,f]
  have ne : q ≠ w (.inl false) := fun e => h ⟨_,e.symm⟩
  simp [chain_off w _ _ q h,ho q h,flipAt,ne]
def rot (θ : ℝ) : Matrix.unitaryGroup Bool ℂ :=
  ⟨Matrix.of fun x y => if x = y then (Real.cos θ : ℂ) else Complex.I * Real.sin θ,by
    rw [Matrix.mem_unitaryGroup_iff',star_eq_conjTranspose]
    ext i j
    cases i <;> cases j <;> simp [Matrix.mul_apply,-Complex.ofReal_sin,-Complex.ofReal_cos] <;> ring_nf
    all_goals rw [Complex.I_sq,Complex.ofReal_cos,Complex.ofReal_sin]; linear_combination Complex.cos_sq_add_sin_sq (θ : ℂ)⟩
lemma rot_eq (θ : ℝ) (q : Fin N) :
    elementaryMatrix (.one q (rot θ)) =
      (Real.cos θ : ℂ) • 1 + (Complex.I * Real.sin θ) • pm (flipAt q) := by
  ext x y
  have ne : y ≠ flipAt q y := by
    intro h
    have e := congrFun h q
    simp [flipAt] at e
  by_cases h : ∀ l, l ≠ q → x l = y l
  · by_cases e : x q = y q
    · have eq : x = y := funext fun l => if hl : l = q then hl.symm ▸ e else h l hl
      subst x
      simp [elementaryMatrix,rot,pm,ne]
    have eq : x = flipAt q y := by
      funext l
      by_cases hl : l = q
      · subst l
        simp [flipAt]
        cases a : x q <;> cases b : y q <;> simp_all
      simp [flipAt,hl,h l hl]
    have xy : x ≠ y := fun h => e (congrFun h q)
    simp only [elementaryMatrix,if_pos h]
    simp [rot,pm,e,xy,if_pos eq]
  have xy : x ≠ y := by rintro rfl; simp at h
  have xf : x ≠ flipAt q y := by rintro rfl; exact h fun l hl => by simp [flipAt,hl]
  simp only [elementaryMatrix,if_neg h]
  simp [pm,xy,xf]
def pulse (θ : ℝ) (p : Qubits N → Qubits N) : Mat N :=
  (Real.cos θ : ℂ) • 1 + (Complex.I * Real.sin θ) • pm p
lemma implement (θ : ℝ) (p : Qubits N → Qubits N) (hp : Spec w p) :
    ∃ l : List (ElementaryGate N), l.length = 2*n+1 ∧ ev l = pulse θ p := by
  let l := gates w (allBits n)
  refine ⟨l ++ ([.one (w (.inl false)) (rot θ)] ++ l),?_,?_⟩
  · simp [l,gates,allBits]; omega
  obtain ⟨a,b⟩ := sandwich w p hp
  unfold l
  rw [ev_app,ev_app,ev_one,chain_ev,rot_eq,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,
    Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,Matrix.smul_mul,pm_mul,pm_mul,pm_mul,a,pm_id]
  unfold pulse
  rw [Function.comp_assoc,b]
def valid (n : ℕ) (g : ℕ × Mat N) : Prop :=
  (g.1 = 1 ∧ ∃ e : ElementaryGate N, g.2 = elementaryMatrix e) ∨
  (g.1 = 2*n+1 ∧ ∃ (θ : ℝ) (w : Wires n N) (p : Qubits N → Qubits N),
    Spec w p ∧ g.2 = pulse θ p)
lemma compile (plan : List (ℕ × Mat N)) (ok : ∀ g ∈ plan, valid n g) :
    ∃ l : List (ElementaryGate N), l.length = (plan.map Prod.fst).sum ∧
      ev l = (plan.map Prod.snd).foldl (fun V G => G * V) 1 := by
  induction plan with
  | nil => exact ⟨[],rfl,rfl⟩
  | cons g t ih =>
    obtain ⟨l,hl,el⟩ := ih fun i h => ok i (List.mem_cons_of_mem _ h)
    have one : ∃ k : List (ElementaryGate N), k.length = g.1 ∧ ev k = g.2 := by
      rcases ok g (by simp) with ⟨h,e,he⟩|⟨h,θ,w,p,hp,he⟩
      · exact ⟨[e],h.symm,(ev_one e).trans he.symm⟩
      rw [h,he]
      exact implement w θ p hp
    obtain ⟨k,hk,ek⟩ := one
    refine ⟨k++l,by simp [hl,hk],?_⟩
    rw [ev_app,ek,el,List.map_cons,List.foldl_cons,mul_one,← fold_aux]

section Return
variable {D R : Type} [Fintype D] [DecidableEq D] [Fintype R] [DecidableEq R]
omit [DecidableEq D] in
lemma block_mul (r : R) (B : Matrix D D ℂ) (M : Matrix (D × R) (D × R) ℂ) :
    let z := fun x : D => (x,r)
    ((B ⊗ₖ (1 : Matrix R R ℂ)) * M).submatrix z z = B * M.submatrix z z := by
  intro z
  ext i j
  simp [z,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply]

set_option maxHeartbeats 800000 in
lemma return_facts (r : R) (θ : ℝ) (B : Matrix D D ℂ) (S : Matrix (D × R) (D × R) ℂ)
    (hb : B ∈ unitary _) (hs : Sᴴ = S) (hs2 : S * S = 1) :
    let z := fun x : D => (x,r)
    let P := S.submatrix z z
    let A := 1 + ((Real.cos θ : ℂ) + Complex.I * Real.sin θ - 1) • P
    let M := (Real.cos θ : ℂ) • 1 + (Complex.I * Real.sin θ) • S
    let J := ((B ⊗ₖ (1 : Matrix R R ℂ)) * M).submatrix id z
    P * P = P →
    B * A ∈ unitary _ ∧ (1-P)ᴴ = 1-P ∧ (1-P)*(1-P) = 1-P ∧ Jᴴ * J = 1 ∧
    J.submatrix z id = B * A * (1 - ((1 - Real.cos θ : ℝ) : ℂ) • (1-P)) := by
  intro z P A M J hp
  have hh : Pᴴ = P := by unfold P; rw [conjTranspose_submatrix,hs]
  have hz : Function.Injective z := fun _ _ e => congrArg Prod.fst e
  refine ⟨mul_mem hb ?_,?_,?_,?_,?_⟩
  · rw [Matrix.mem_unitaryGroup_iff',star_eq_conjTranspose]
    simp only [A,conjTranspose_add,conjTranspose_smul,conjTranspose_one,hh,add_mul,mul_add,
      smul_mul_assoc,mul_smul_comm,hp,Matrix.one_mul,Matrix.mul_one,Complex.star_def,map_sub,
      map_add,map_one,map_mul,Complex.conj_ofReal,Complex.conj_I]
    match_scalars <;> ring_nf
    all_goals rw [Complex.I_sq]; linear_combination Complex.cos_sq_add_sin_sq (θ : ℂ)
  · rw [conjTranspose_sub,conjTranspose_one,hh]
  · rw [sub_mul,one_mul,mul_sub,mul_one,hp,sub_self,sub_zero]
  · have hm : Mᴴ * M = 1 := by
      simp only [M,conjTranspose_add,conjTranspose_smul,hs,add_mul,mul_add,
        smul_mul_assoc,mul_smul_comm,hs2,Matrix.one_mul,Matrix.mul_one,conjTranspose_one,
        star_mul',Complex.star_def,Complex.conj_ofReal,Complex.conj_I,neg_mul]
      match_scalars <;> ring_nf
      all_goals rw [Complex.I_sq]; linear_combination Complex.cos_sq_add_sin_sq (θ : ℂ)
    let U := (B ⊗ₖ (1 : Matrix R R ℂ)) * M
    have hu : Uᴴ * U = 1 := by
      unfold U
      rw [conjTranspose_mul,conjTranspose_kronecker,conjTranspose_one,mul_assoc,
        ← mul_assoc _ (B ⊗ₖ _),← mul_kronecker_mul,show Bᴴ * B = 1 from hb.1,
        Matrix.one_mul,one_kronecker_one,Matrix.one_mul,hm]
    unfold J
    rw [conjTranspose_submatrix]
    exact (submatrix_mul_equiv Uᴴ U z (Equiv.refl _) z).trans (by rw [hu,submatrix_one z hz])
  change ((B ⊗ₖ (1 : Matrix R R ℂ)) * M).submatrix z z = _
  rw [block_mul r,Matrix.mul_assoc]
  congr 1
  have he : M.submatrix z z = (Real.cos θ : ℂ) • 1 + (Complex.I * Real.sin θ) • P := by
    unfold M
    rw [submatrix_add,Pi.add_apply,submatrix_smul,submatrix_smul]
    simp only [Pi.add_apply,Pi.smul_apply,submatrix_one z hz]
    rfl
  change M.submatrix z z = _
  rw [he]
  simp only [A,Matrix.add_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.one_mul,Matrix.mul_one,hp,Complex.ofReal_sub,Complex.ofReal_one,smul_sub]
  module
end Return
end PulseCompiler
open PulseCompiler
set_option maxHeartbeats 1600000 in
theorem solution :
    ∃ (B : ℝ) (F : EmulatorFamily), 0 < B ∧
    ∀ (n k : ℕ), 2 ≤ k → ∀ (a : Fin k) (T m : ℕ), 1 ≤ m → ∀ h : Fin T → Fin k,
      let cost := B * (4 * (T : ℝ) + 1) * m
      let L := (4*T+1)*m
      let δ := 1 - Real.cos (Real.pi / m)
      ((F n k a T m h).copies : ℝ) ≤ cost ∧
      ((F n k a T m h).gates.length : ℝ) ≤ cost * n ∧
      ∀ (phi : Fin k → EuclideanSpace ℂ (Qubits n)), (∀ j, IsState (phi j)) →
      ∀ U : Matrix.unitaryGroup (Qubits n) ℂ,
      let u := (U : Matrix (Qubits n) (Qubits n) ℂ)
      let W := erasureGate phi a
      ∃ r : ℕ,
      let D := Qubits n × Qubits r
      ∃ (σ : Matrix (Qubits r) (Qubits r) ℂ)
        (V Q : ℕ → Matrix D D ℂ)
        (J : ℕ → Matrix (D × Qubits n) D ℂ),
      IsDensityMatrix σ ∧
      (∀ i < L, V i ∈ unitary _ ∧ (Q i)ᴴ = Q i ∧ Q i * Q i = Q i ∧
        (J i)ᴴ * J i = 1 ∧
        (J i).submatrix (fun x => (x, fun _ => false)) id = V i * (1 - (δ : ℂ) • Q i)) ∧
      ∀ rho : Matrix (Qubits n) (Qubits n) ℂ, IsDensityMatrix rho →
      ∃ X Y : ℕ → Matrix D D ℂ,
        X 0 = rho ⊗ₖ σ ∧ Y 0 = X 0 ∧
        (∀ i < L, X (i+1) = traceRight (J i * X i * (J i)ᴴ) ∧
          Y (i+1) = densityConjugation (V i) (Y i)) ∧
        traceRight (X L) = (F n k a T m h).output (inputOutputRecords phi u) rho ∧
        traceRight (Y L) = traceRight (densityConjugation
          (historyUnitary (transportedGate u W) h)ᴴ
          (pureDensity (act u (phi a)) ⊗ₖ traceLeft (densityConjugation (historyUnitary W h)
            (rho ⊗ₖ pureDensity (minusRegister T))))) := by
  classical
  obtain ⟨B,F,hB,hF⟩ := register_pulse_history
  dsimp only at hF
  choose! plan hp using hF
  have hcomp (n k : ℕ) (hk : 2 ≤ k) (a : Fin k) (T m : ℕ) (hm : 1 ≤ m) (h : Fin T → Fin k) :=
    compile (n:=n) (plan n k a T m h) (hp n k hk a T m hm h).1
  choose! gates hg using hcomp
  refine ⟨B, fun n k a T m h => {F n k a T m h with gates := gates n k a T m h},hB,?_⟩
  intro n k hk a T m hm h cost L δ
  obtain ⟨_,hc,hw,hs⟩ := hp n k hk a T m hm h
  obtain ⟨hlen,hev⟩ := hg n k hk a T m hm h
  refine ⟨hc,?_,?_⟩
  · change ((gates n k a T m h).length : ℝ) ≤ _
    rw [hlen]
    exact hw
  intro phi hphi U u W
  obtain ⟨r,σ,B',S,hσ,hS,hxy⟩ := hs phi hphi U
  refine ⟨r,?_⟩
  intro D
  let z : D → D × Qubits n := fun x => (x,fun _ => false)
  let P := fun i => (S i).submatrix z z
  let θ := Real.pi / m
  let V := fun i => B' i * (1 + ((Real.cos θ : ℂ) + Complex.I * Real.sin θ - 1) • P i)
  let J := fun i => ((B' i ⊗ₖ (1 : Matrix (Qubits n) (Qubits n) ℂ)) *
    ((Real.cos θ : ℂ) • 1 + (Complex.I * Real.sin θ) • S i)).submatrix id z
  refine ⟨σ,V,fun i => 1-P i,J,hσ,?_,?_⟩
  · intro i hi
    obtain ⟨hb,hh,hi2,hp2⟩ := hS i hi
    exact return_facts (fun _ => false) θ (B' i) (S i) hb hh hi2 hp2
  intro rho hrho
  obtain ⟨X,Y,hx,hy,hstep,hout,hideal⟩ := hxy rho hrho
  refine ⟨X,Y,hx,hy,hstep,?_,hideal⟩
  unfold ev at hev
  rw [← hev] at hout
  exact hout
