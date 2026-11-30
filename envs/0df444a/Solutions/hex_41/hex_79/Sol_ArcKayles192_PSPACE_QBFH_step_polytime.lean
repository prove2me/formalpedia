-- Prove2me | solution 1 for ArcKayles192.PSPACE.QBFH.step_polytime
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:20:11.223841+00:00
-- url     : https://prove2.me/submissions/e399869f-bfe0-4a6c-9b7d-419b7d6b2d2b

import Definitions.hex_5f.hex_40.Def_ArcKayles192_PSPACE_QBFH
import Definitions.hex_f8.hex_c2.Def_Complexitylib_0ebd467_Foundations_Data_BitString_List
import Theorems.hex_84.hex_af.Thm_Turing_MultiTapeTM_computableInPolyTime_to_tm2
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Definitions.hex_5b.hex_db.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_List
import Definitions.hex_5f.hex_13.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_Div
import Definitions.hex_00.hex_a0.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Plain

section
namespace ArcKayles192.PSPACE.QBFH.StepNF
open Turing

section Generic
variable {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}

def need : TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => need q
  | .peek _ _ q => need q + 1
  | .pop _ _ q => need q + 1
  | .load _ q => need q
  | .branch _ q₁ q₂ => max (need q₁) (need q₂)
  | .goto _ => 0
  | .halt => 0

structure Eff (K : Type) (Γ : K → Type) (Λ σ : Type) where
  l : Option Λ
  v : σ
  a : K → ℕ
  u : ∀ k, List (Γ k)

def Eff.apply (e : Eff K Γ Λ σ) (S : ∀ k, List (Γ k)) : TM2.Cfg Γ Λ σ :=
  ⟨e.l, e.v, fun k => e.u k ++ (S k).drop (e.a k)⟩

theorem take_cons_take {α : Type} (d : ℕ) (x : α) (l : List α) :
    (x :: l.take d).take d = (x :: l).take d := by
  cases d with
  | zero => rfl
  | succ n => simp [List.take_succ_cons, List.take_take]

theorem nf : ∀ (q : TM2.Stmt Γ Λ σ) (d : ℕ), need q ≤ d →
    ∃ F : σ → (∀ k, List (Γ k)) → Eff K Γ Λ σ,
      ∀ v S, TM2.stepAux q v S = (F v (fun k => (S k).take d)).apply S := by
  intro q
  induction q with
  | push k f q ih =>
    intro d hd
    obtain ⟨F, hF⟩ := ih d (by simpa [need] using hd)
    refine ⟨fun v T =>
      ⟨(F v (fun j => (Function.update T k (f v :: T k) j).take d)).l,
       (F v (fun j => (Function.update T k (f v :: T k) j).take d)).v,
       Function.update (F v (fun j => (Function.update T k (f v :: T k) j).take d)).a k
         ((F v (fun j => (Function.update T k (f v :: T k) j).take d)).a k - 1),
       Function.update (F v (fun j => (Function.update T k (f v :: T k) j).take d)).u k
         (if (F v (fun j => (Function.update T k (f v :: T k) j).take d)).a k = 0 then
            (F v (fun j => (Function.update T k (f v :: T k) j).take d)).u k ++ [f v]
          else (F v (fun j => (Function.update T k (f v :: T k) j).take d)).u k)⟩, ?_⟩
    intro v S
    rw [TM2.stepAux, hF]
    have hT : (fun j => (Function.update (fun j => (S j).take d) k (f v :: (S k).take d) j).take d)
        = (fun j => (Function.update S k (f v :: S k) j).take d) := by
      funext j
      by_cases hj : j = k
      · subst hj; simp [take_cons_take]
      · simp [Function.update_of_ne hj]
    simp only [hT]
    generalize F v (fun j => (Function.update S k (f v :: S k) j).take d) = e
    simp only [Eff.apply, TM2.Cfg.mk.injEq, true_and]
    funext j
    by_cases hj : j = k
    · subst hj
      simp only [Function.update_self]
      rcases h : e.a j with _ | n
      · simp
      · simp
    · simp [Function.update_of_ne hj]
  | peek k f q ih =>
    intro d hd
    obtain ⟨F, hF⟩ := ih d (by simp [need] at hd; omega)
    refine ⟨fun v T => F (f v (T k).head?) T, ?_⟩
    intro v S
    have hh : ((S k).take d).head? = (S k).head? := by
      obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by simp [need] at hd; omega⟩
      cases S k <;> simp
    rw [TM2.stepAux, hF]
    simp only [hh]
  | pop k f q ih =>
    intro d hd
    obtain ⟨F, hF⟩ := ih (d - 1) (by simp [need] at hd; omega)
    refine ⟨fun v T =>
      ⟨(F (f v (T k).head?) (Function.update (fun j => (T j).take (d - 1)) k (T k).tail)).l,
       (F (f v (T k).head?) (Function.update (fun j => (T j).take (d - 1)) k (T k).tail)).v,
       Function.update
         (F (f v (T k).head?) (Function.update (fun j => (T j).take (d - 1)) k (T k).tail)).a k
         ((F (f v (T k).head?)
           (Function.update (fun j => (T j).take (d - 1)) k (T k).tail)).a k + 1),
       (F (f v (T k).head?) (Function.update (fun j => (T j).take (d - 1)) k (T k).tail)).u⟩, ?_⟩
    intro v S
    obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by simp [need] at hd; omega⟩
    have hh : ((S k).take (n + 1)).head? = (S k).head? := by cases S k <;> simp
    have hT : Function.update (fun j => ((S j).take (n + 1)).take (n + 1 - 1)) k
        ((S k).take (n + 1)).tail = fun j => (Function.update S k (S k).tail j).take (n + 1 - 1) := by
      funext j
      by_cases hj : j = k
      · subst hj; cases S j <;> simp
      · simp [Function.update_of_ne hj, List.take_take]
    rw [TM2.stepAux, hF]
    simp only [hh, hT]
    generalize F (f v (S k).head?) (fun j => (Function.update S k (S k).tail j).take (n + 1 - 1)) = e
    simp only [Eff.apply, TM2.Cfg.mk.injEq, true_and]
    funext j
    by_cases hj : j = k
    · subst hj; simp [List.drop_tail]
    · simp [Function.update_of_ne hj]
  | load a q ih =>
    intro d hd
    obtain ⟨F, hF⟩ := ih d (by simpa [need] using hd)
    exact ⟨fun v T => F (a v) T, fun v S => by rw [TM2.stepAux, hF]⟩
  | branch p q₁ q₂ ih₁ ih₂ =>
    intro d hd
    obtain ⟨F₁, hF₁⟩ := ih₁ d (by simp [need] at hd; omega)
    obtain ⟨F₂, hF₂⟩ := ih₂ d (by simp [need] at hd; omega)
    refine ⟨fun v T => cond (p v) (F₁ v T) (F₂ v T), fun v S => ?_⟩
    rw [TM2.stepAux]
    cases h : p v
    · simp [hF₂, h]
    · simp [hF₁, h]
  | goto f =>
    intro d _
    exact ⟨fun v _ => ⟨some (f v), v, fun _ => 0, fun _ => []⟩, fun v S => by
      simp [TM2.stepAux, Eff.apply]⟩
  | halt =>
    intro d _
    exact ⟨fun v _ => ⟨none, v, fun _ => 0, fun _ => []⟩, fun v S => by
      simp [TM2.stepAux, Eff.apply]⟩

end Generic

section Machine
variable (M : FinTM2)

noncomputable def dM : ℕ := (Finset.univ : Finset M.Λ).sup (fun l => need (M.m l))

theorem need_le_dM (l : M.Λ) : need (M.m l) ≤ dM M :=
  Finset.le_sup (f := fun l => need (M.m l)) (Finset.mem_univ l)

noncomputable def G : Option M.Λ → M.σ → (∀ k, List (M.Γ k)) → Eff M.K M.Γ M.Λ M.σ
  | none, v, _ => ⟨none, v, fun _ => 0, fun _ => []⟩
  | some l, v, T => Classical.choose (nf (M.m l) (dM M) (need_le_dM M l)) v T

theorem stepTotal_eq (c : CfgT M) :
    stepTotal M c = (G M c.l c.var (fun k => (c.stk k).take (dM M))).apply c.stk := by
  obtain ⟨l, v, S⟩ := c
  cases l with
  | none =>
    simp [stepTotal, FinTM2.step, TM2.step, G, Eff.apply]
    rfl
  | some l =>
    simp only [stepTotal, FinTM2.step, TM2.step, G]
    exact Classical.choose_spec (nf (M.m l) (dM M) (need_le_dM M l)) v S

end Machine

end ArcKayles192.PSPACE.QBFH.StepNF
end

section
namespace ArcKayles192.PSPACE.QBFH
open Turing

theorem ucode_count (B j : ℕ) (hj : j ≤ B) : (ucode B j).count true = j := by
  simp [ucode, List.count_replicate, Nat.min_eq_left hj]

theorem ucode_inj {B j j' : ℕ} (hj : j ≤ B) (hj' : j' ≤ B) (h : ucode B j = ucode B j') :
    j = j' := by
  rw [← ucode_count B j hj, ← ucode_count B j' hj', h]

theorem flatMap_inj_of_length {α β : Type*} (f g : α → List β) (c : ℕ)
    (hf : ∀ a, (f a).length = c) (hg : ∀ a, (g a).length = c) :
    ∀ (l : List α), l.flatMap f = l.flatMap g → ∀ a ∈ l, f a = g a := by
  intro l
  induction l with
  | nil => simp
  | cons x l ih =>
    intro h a ha
    simp only [List.flatMap_cons] at h
    have h2 := List.append_inj h (by rw [hf, hg])
    rcases List.mem_cons.mp ha with rfl | ha
    · exact h2.1
    · exact ih h2.2 a ha

theorem symCard_le_width (M : FinTM2) (k : M.K) : symCard M k ≤ width M := by
  have : symCard M k ≤ ∑ k, symCard M k :=
    Finset.single_le_sum (f := fun k => symCard M k) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
  unfold width; omega

theorem labIdx_le (M : FinTM2) (l : Option M.Λ) : labIdx M l ≤ width M := by
  cases l with
  | none => simp [labIdx]
  | some l =>
    simp only [labIdx]
    have := (Fintype.equivFin M.Λ l).isLt
    unfold width; omega

theorem labIdx_inj (M : FinTM2) {l l' : Option M.Λ} (h : labIdx M l = labIdx M l') : l = l' := by
  cases l <;> cases l' <;> simp_all [labIdx]
  exact (Fintype.equivFin M.Λ).injective (Fin.ext h)

theorem stIdx_le (M : FinTM2) (v : M.σ) : stIdx M v ≤ width M := by
  simp only [stIdx]
  have := (Fintype.equivFin M.σ v).isLt
  unfold width; omega

theorem stIdx_inj (M : FinTM2) {v v' : M.σ} (h : stIdx M v = stIdx M v') : v = v' := by
  simp only [stIdx] at h
  exact (Fintype.equivFin M.σ).injective (Fin.ext h)

theorem symIdx_spec (M : FinTM2) (k : M.K) (hfin : (Sym M k).Finite) (γ : M.Γ k)
    (hγ : γ ∈ Sym M k) : 1 ≤ symIdx M k γ ∧ symIdx M k γ ≤ symCard M k := by
  classical
  unfold symIdx symCard
  rw [dif_pos ⟨hfin, hγ⟩, dif_pos hfin]
  have := ((@Fintype.equivFin _ hfin.fintype) ⟨γ, hγ⟩).isLt
  constructor <;> omega

theorem symIdx_inj (M : FinTM2) (k : M.K) (hfin : (Sym M k).Finite) {γ γ' : M.Γ k}
    (hγ : γ ∈ Sym M k) (hγ' : γ' ∈ Sym M k) (h : symIdx M k γ = symIdx M k γ') : γ = γ' := by
  classical
  unfold symIdx at h
  rw [dif_pos ⟨hfin, hγ⟩, dif_pos ⟨hfin, hγ'⟩] at h
  have h2 := (@Fintype.equivFin _ hfin.fintype).injective
    (a₁ := ⟨γ, hγ⟩) (a₂ := ⟨γ', hγ'⟩) (Fin.ext (by omega))
  exact congrArg Subtype.val h2

theorem cellIdx_le (M : FinTM2) (k : M.K) (hfin : (Sym M k).Finite) (o : Option (M.Γ k))
    (ho : ∀ γ ∈ o, γ ∈ Sym M k) : cellIdx M k o ≤ width M := by
  cases o with
  | none => simp [cellIdx]
  | some γ =>
    simp only [cellIdx]
    exact (symIdx_spec M k hfin γ (ho γ rfl)).2.trans (symCard_le_width M k)

theorem cellIdx_inj (M : FinTM2) (k : M.K) (hfin : (Sym M k).Finite) {o o' : Option (M.Γ k)}
    (ho : ∀ γ ∈ o, γ ∈ Sym M k) (ho' : ∀ γ ∈ o', γ ∈ Sym M k)
    (h : cellIdx M k o = cellIdx M k o') : o = o' := by
  cases o with
  | none =>
    cases o' with
    | none => rfl
    | some γ' =>
      simp only [cellIdx] at h
      have := (symIdx_spec M k hfin γ' (ho' γ' rfl)).1; omega
  | some γ =>
    cases o' with
    | none =>
      simp only [cellIdx] at h
      have := (symIdx_spec M k hfin γ (ho γ rfl)).1; omega
    | some γ' =>
      simp only [cellIdx] at h
      rw [symIdx_inj M k hfin (ho γ rfl) (ho' γ' rfl) h]

end ArcKayles192.PSPACE.QBFH
end

section
namespace ArcKayles192.PSPACE.QBFH
open Turing

theorem ucode_length (B j : ℕ) : (ucode B j).length = B := by
  simp only [ucode, List.length_append, List.length_replicate]; omega

theorem flatMap_const_length {α β : Type*} (l : List α) (f : α → List β) (c : ℕ)
    (h : ∀ a, (f a).length = c) : (l.flatMap f).length = l.length * c := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, h, ih]; ring

theorem encCfg_length (M : FinTM2) (P : ℕ) (c : CfgT M) :
    (encCfg M P c).length = encLen M P := by
  unfold encCfg encLen
  rw [List.length_append, List.length_append, ucode_length, ucode_length,
    flatMap_const_length _ _ (P * width M)]
  · have : (kList M).length = Fintype.card M.K := by simp [kList]
    rw [this]; ring
  · intro k
    rw [flatMap_const_length _ _ (width M)]
    · simp
    · intro i; exact ucode_length _ _

theorem pushed_finite (M : FinTM2) : ∀ q : Turing.TM2.Stmt M.Γ M.Λ M.σ, (pushed M q).Finite := by
  intro q
  induction q with
  | push k f q ih => exact (Set.finite_range _).union ih
  | peek _ _ q ih => exact ih
  | pop _ _ q ih => exact ih
  | load _ q ih => exact ih
  | branch _ q₁ q₂ ih₁ ih₂ => exact ih₁.union ih₂
  | goto _ => exact Set.finite_empty
  | halt => exact Set.finite_empty

theorem sym_finite (M : FinTM2) [Finite (M.Γ M.k₁)] (k : M.K) : (Sym M k).Finite := by
  apply Set.Finite.union
  · have hU : (⋃ l, pushed M (M.m l)).Finite := Set.finite_iUnion (fun l => pushed_finite M _)
    exact hU.preimage (fun _ _ _ _ h => by simpa using h)
  · by_cases h0 : k = M.k₀
    · subst h0; exact Set.toFinite _
    · by_cases h1 : k = M.k₁
      · subst h1; exact Set.toFinite _
      · convert Set.finite_empty
        ext γ; simp [h0, h1]

theorem encCfg_inj (M : FinTM2) [Finite (M.Γ M.k₁)] (P : ℕ) (c c' : CfgT M)
    (hc : Good M P c) (hc' : Good M P c') (h : encCfg M P c = encCfg M P c') : c = c' := by
  obtain ⟨l, v, S⟩ := c
  obtain ⟨l', v', S'⟩ := c'
  have hfin := sym_finite M
  unfold encCfg at h
  simp only [List.append_assoc] at h
  obtain ⟨h1, h2⟩ := List.append_inj h (by rw [ucode_length, ucode_length])
  obtain ⟨h2, h3⟩ := List.append_inj h2 (by rw [ucode_length, ucode_length])
  have hl := labIdx_inj M (ucode_inj (labIdx_le M _) (labIdx_le M _) h1)
  have hv := stIdx_inj M (ucode_inj (stIdx_le M _) (stIdx_le M _) h2)
  have hlen : ∀ (T : ∀ k, List (M.Γ k)) (k : M.K),
      ((List.range P).flatMap (fun i => ucode (width M) (cellIdx M k (T k)[i]?))).length =
        P * width M := by
    intro T k
    rw [flatMap_const_length _ _ (width M)]
    · simp
    · intro i; exact ucode_length _ _
  have hS : S = S' := by
    funext k
    have hk := flatMap_inj_of_length _ _ (P * width M) (hlen S) (hlen S') (kList M) h3 k
      (by simp [kList])
    have hi := flatMap_inj_of_length _ _ (width M) (fun _ => ucode_length _ _)
      (fun _ => ucode_length _ _) _ hk
    have hsz : ∀ (T : ∀ k, List (M.Γ k)), stackSize M ⟨l, v, T⟩ ≤ P → (T k).length ≤ P := by
      intro T hT
      have : (T k).length ≤ ∑ k, (T k).length :=
        Finset.single_le_sum (f := fun k => (T k).length) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ k)
      exact this.trans hT
    have hsz' : ∀ (T : ∀ k, List (M.Γ k)), stackSize M ⟨l', v', T⟩ ≤ P → (T k).length ≤ P := by
      intro T hT
      have : (T k).length ≤ ∑ k, (T k).length :=
        Finset.single_le_sum (f := fun k => (T k).length) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ k)
      exact this.trans hT
    have hL := hsz S hc.2
    have hL' := hsz' S' hc'.2
    apply List.ext_getElem?
    intro i
    by_cases hiP : i < P
    · have := hi i (List.mem_range.mpr hiP)
      have ho : ∀ γ ∈ (S k)[i]?, γ ∈ Sym M k := fun γ hγ =>
        hc.1 k γ (List.mem_of_getElem? hγ)
      have ho' : ∀ γ ∈ (S' k)[i]?, γ ∈ Sym M k := fun γ hγ =>
        hc'.1 k γ (List.mem_of_getElem? hγ)
      exact cellIdx_inj M k (hfin k) ho ho'
        (ucode_inj (cellIdx_le M k (hfin k) _ ho) (cellIdx_le M k (hfin k) _ ho') this)
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
  subst hl hv hS
  rfl

end ArcKayles192.PSPACE.QBFH
end

section
namespace ArcKayles192.PSPACE.QBFH.StepNF
open Turing AMRangeAvoid.Characterization

section Prog
variable {ι : Type} (B κ dM : ℕ) (Kl : List ι) (idx : ι → ℕ)

def pOf (n : ℕ) : ℕ := (n - 2 - 4 * B) / (2 + 2 * B * κ)

def eOf (x : List Bool) : List Bool := x.drop (x.length - B * (2 + κ * pOf B κ x.length))

def bodyOf (x : List Bool) : List Bool := (eOf B κ x).drop (2 * B)

def rowOf (x : List Bool) (i : ι) : List Bool :=
  Cslib.BitString.listRow (B * pOf B κ x.length) (idx i) (bodyOf B κ x)

def keyOf (x : List Bool) : List Bool :=
  (eOf B κ x).take (2 * B) ++
    Kl.flatMap (fun i => (rowOf B κ idx x i ++ List.replicate (B * dM) false).take (B * dM))

def hOut (labT : List Bool → List Bool) (uT : List Bool → ι → List Bool)
    (aT : List Bool → ι → ℕ) (x : List Bool) : List Bool :=
  labT (keyOf B κ dM Kl idx x) ++
    Kl.flatMap (fun i => (uT (keyOf B κ dM Kl idx x) i ++
      (rowOf B κ idx x i).drop (B * aT (keyOf B κ dM Kl idx x) i) ++
      List.replicate (B * pOf B κ x.length) false).take (B * pOf B κ x.length))

theorem keyOf_length_le (x : List Bool) :
    (keyOf B κ dM Kl idx x).length ≤ 2 * B + Kl.length * (B * dM) := by
  unfold keyOf
  rw [List.length_append, flatMap_const_length _ _ (B * dM)]
  · have := List.length_take_le (2 * B) (eOf B κ x)
    omega
  · intro i; simp

end Prog

section ListLemmas

theorem take_append_rep {α : Type} (X : List α) (b : α) {n m : ℕ} (h : n ≤ m) :
    (X ++ List.replicate m b).take n = (X ++ List.replicate n b).take n := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [List.replicate_add, ← List.append_assoc, List.take_append_of_le_length]
  simp

theorem flatMap_range_rep (B P : ℕ) :
    (List.range P).flatMap (fun _ => List.replicate B false) = List.replicate (B * P) false := by
  induction P with
  | zero => simp
  | succ p ih =>
    rw [List.range_succ, List.flatMap_append, ih, Nat.mul_succ, List.replicate_add]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]

theorem cells_eq {α : Type} (B : ℕ) (g : Option α → List Bool) (hg : ∀ o, (g o).length = B)
    (hnone : g none = List.replicate B false) :
    ∀ (L : List α) (P : ℕ), (List.range P).flatMap (fun i => g L[i]?) =
      ((L.flatMap (fun a => g (some a))) ++ List.replicate (B * P) false).take (B * P)
  | [], P => by
    simp only [List.getElem?_nil, hnone, List.flatMap_nil, List.nil_append]
    rw [flatMap_range_rep]; simp
  | a :: L, 0 => by simp
  | a :: L, p + 1 => by
    rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ]
    rw [cells_eq B g hg hnone L p, List.flatMap_cons, List.append_assoc,
      List.take_append (l₁ := g (some a)),
      List.take_of_length_le (l := g (some a)) (by rw [hg]; nlinarith), hg,
      show B * (p + 1) - B = B * p by rw [Nat.mul_succ]; omega]
    congr 1
    exact (take_append_rep _ _ (Nat.mul_le_mul_left B (Nat.le_succ p))).symm

theorem flatMap_drop {α β : Type} (f : α → List β) (B : ℕ) (hf : ∀ a, (f a).length = B) :
    ∀ (S : List α) (a : ℕ), (S.drop a).flatMap f = (S.flatMap f).drop (B * a)
  | [], a => by simp
  | s :: S, 0 => by simp
  | s :: S, a + 1 => by
    have h0 : (f s).drop (B * (a + 1)) = [] := List.drop_eq_nil_of_le (by rw [hf]; nlinarith)
    rw [List.drop_succ_cons, flatMap_drop f B hf S a, List.flatMap_cons,
      List.drop_append (l₁ := f s), h0, hf, List.nil_append, show B * (a + 1) - B = B * a by rw [Nat.mul_succ]; omega]

theorem listRow_flatMap {ι : Type} [DecidableEq ι] (W : ℕ) (g : ι → List Bool)
    (hg : ∀ i, (g i).length = W) :
    ∀ (l : List ι) (k : ι), k ∈ l → Cslib.BitString.listRow W (l.idxOf k) (l.flatMap g) = g k
  | [], k, h => by simp at h
  | a :: l, k, h => by
    by_cases hak : a = k
    · subst hak
      simp only [List.idxOf_cons_self, List.flatMap_cons, Cslib.BitString.listRow, zero_mul,
        List.drop_zero, List.append_assoc]
      rw [List.take_append_of_le_length (by rw [hg]), List.take_of_length_le (by rw [hg])]
    · have hk : k ∈ l := by
        rcases List.mem_cons.mp h with h | h
        · exact absurd h.symm hak
        · exact h
      have ih := listRow_flatMap W g hg l k hk
      rw [List.idxOf_cons_ne _ hak, List.flatMap_cons]
      unfold Cslib.BitString.listRow at ih ⊢
      have h0 : (g a).drop ((l.idxOf k + 1) * W) = [] :=
        List.drop_eq_nil_of_le (by rw [hg]; nlinarith)
      rw [List.drop_append (l₁ := g a), h0, hg, List.nil_append, show (l.idxOf k + 1) * W - W = l.idxOf k * W by
          rw [Nat.succ_mul]; omega, ih]

theorem block_eq (A X : List Bool) (a n : ℕ) (hX : X.length ≤ n) :
    (A ++ ((X ++ List.replicate n false).take n).drop a ++ List.replicate n false).take n =
      (A ++ X.drop a ++ List.replicate n false).take n := by
  have h1 : (X ++ List.replicate n false).take n = X ++ List.replicate (n - X.length) false := by
    rw [List.take_append, List.take_of_length_le hX, List.take_replicate,
      Nat.min_eq_left (Nat.sub_le _ _)]
  rw [h1, List.drop_append (l₁ := X), List.drop_replicate]
  have := take_append_rep (A ++ X.drop a) false (n := n)
    (m := n - X.length - (a - X.length) + n) (by omega)
  rw [List.replicate_add] at this
  simpa only [List.append_assoc] using this

end ListLemmas

section Machine
variable (M : FinTM2)

noncomputable def cellsOf (P : ℕ) (k : M.K) (L : List (M.Γ k)) : List Bool :=
  (List.range P).flatMap (fun i => ucode (width M) (cellIdx M k L[i]?))

noncomputable def bitsOf (k : M.K) (L : List (M.Γ k)) : List Bool :=
  L.flatMap (fun γ => ucode (width M) (cellIdx M k (some γ)))

theorem bitsOf_length (k : M.K) (L : List (M.Γ k)) :
    (bitsOf M k L).length = width M * L.length := by
  unfold bitsOf
  rw [flatMap_const_length _ _ (width M) (fun _ => ucode_length _ _), Nat.mul_comm]

theorem bitsOf_append_drop (k : M.K) (u S : List (M.Γ k)) (a : ℕ) :
    bitsOf M k (u ++ S.drop a) = bitsOf M k u ++ (bitsOf M k S).drop (width M * a) := by
  unfold bitsOf
  rw [List.flatMap_append, flatMap_drop _ (width M) (fun _ => ucode_length _ _)]

theorem cellsOf_eq (P : ℕ) (k : M.K) (L : List (M.Γ k)) :
    cellsOf M P k L = (bitsOf M k L ++ List.replicate (width M * P) false).take (width M * P) :=
  cells_eq (width M) (fun o => ucode (width M) (cellIdx M k o)) (fun _ => ucode_length _ _)
    (by simp [ucode, cellIdx]) L P

theorem cellsOf_length (P : ℕ) (k : M.K) (L : List (M.Γ k)) :
    (cellsOf M P k L).length = width M * P := by
  unfold cellsOf
  rw [flatMap_const_length _ _ (width M) (fun _ => ucode_length _ _)]
  simp [Nat.mul_comm]

theorem encCfg_eq (P : ℕ) (c : CfgT M) :
    encCfg M P c = ucode (width M) (labIdx M c.l) ++ ucode (width M) (stIdx M c.var) ++
      (kList M).flatMap (fun k => cellsOf M P k (c.stk k)) := rfl

def GoodT (d : ℕ) (c : CfgT M) : Prop :=
  (∀ k, ∀ γ ∈ c.stk k, γ ∈ Sym M k) ∧ ∀ k, (c.stk k).length ≤ d

theorem encCfg_inj' [Finite (M.Γ M.k₁)] (P : ℕ) (c c' : CfgT M)
    (hc : GoodT M P c) (hc' : GoodT M P c') (h : encCfg M P c = encCfg M P c') : c = c' := by
  obtain ⟨l, v, S⟩ := c
  obtain ⟨l', v', S'⟩ := c'
  have hfin := sym_finite M
  unfold encCfg at h
  simp only [List.append_assoc] at h
  obtain ⟨h1, h2⟩ := List.append_inj h (by rw [ucode_length, ucode_length])
  obtain ⟨h2, h3⟩ := List.append_inj h2 (by rw [ucode_length, ucode_length])
  have hl := labIdx_inj M (ucode_inj (labIdx_le M _) (labIdx_le M _) h1)
  have hv := stIdx_inj M (ucode_inj (stIdx_le M _) (stIdx_le M _) h2)
  have hlen : ∀ (T : ∀ k, List (M.Γ k)) (k : M.K),
      ((List.range P).flatMap (fun i => ucode (width M) (cellIdx M k (T k)[i]?))).length =
        P * width M := by
    intro T k
    rw [flatMap_const_length _ _ (width M)]
    · simp
    · intro i; exact ucode_length _ _
  have hS : S = S' := by
    funext k
    have hk := flatMap_inj_of_length _ _ (P * width M) (hlen S) (hlen S') (kList M) h3 k
      (by simp [kList])
    have hi := flatMap_inj_of_length _ _ (width M) (fun _ => ucode_length _ _)
      (fun _ => ucode_length _ _) _ hk
    have hL := hc.2 k
    have hL' := hc'.2 k
    apply List.ext_getElem?
    intro i
    by_cases hiP : i < P
    · have := hi i (List.mem_range.mpr hiP)
      have ho : ∀ γ ∈ (S k)[i]?, γ ∈ Sym M k := fun γ hγ =>
        hc.1 k γ (List.mem_of_getElem? hγ)
      have ho' : ∀ γ ∈ (S' k)[i]?, γ ∈ Sym M k := fun γ hγ =>
        hc'.1 k γ (List.mem_of_getElem? hγ)
      exact cellIdx_inj M k (hfin k) ho ho'
        (ucode_inj (cellIdx_le M k (hfin k) _ ho) (cellIdx_le M k (hfin k) _ ho') this)
    · simp only at hL hL'
      rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
  subst hl hv hS
  rfl

noncomputable def trunc (c : CfgT M) : CfgT M := ⟨c.l, c.var, fun k => (c.stk k).take (dM M)⟩

noncomputable def idxK (k : M.K) : ℕ := (kList M).idxOf k

noncomputable def decodeKey (key : List Bool) : Option (CfgT M) := by
  classical
  exact if h : ∃ c : CfgT M, GoodT M (dM M) c ∧ encCfg M (dM M) c = key then
    some (Classical.choose h) else none

noncomputable def effT (key : List Bool) : Option (Eff M.K M.Γ M.Λ M.σ) :=
  (decodeKey M key).map (fun c => G M c.l c.var c.stk)

noncomputable def labT (key : List Bool) : List Bool :=
  ((effT M key).map
    (fun e => ucode (width M) (labIdx M e.l) ++ ucode (width M) (stIdx M e.v))).getD []

noncomputable def uT (key : List Bool) (k : M.K) : List Bool :=
  ((effT M key).map (fun e => bitsOf M k (e.u k))).getD []

noncomputable def aT (key : List Bool) (k : M.K) : ℕ :=
  ((effT M key).map (fun e => e.a k)).getD 0

noncomputable def hM : List Bool → List Bool :=
  hOut (width M) (Fintype.card M.K) (dM M) (kList M) (idxK M) (labT M) (uT M) (aT M)

theorem parse (B κ P : ℕ) (e : List Bool) (he : e.length = B * (2 + κ * P)) :
    pOf B κ (tupleCode [List.replicate P true, e]).length = P ∧
      eOf B κ (tupleCode [List.replicate P true, e]) = e := by
  have hx : tupleCode [List.replicate P true, e] =
      (List.replicate P true ++ [false] ++ List.replicate P true ++
        List.replicate (B * (2 + κ * P)) true ++ [false]) ++ e := by
    simp [tupleCode, frame, he]
    rw [List.replicate_add, List.append_assoc]
  have hlen : (tupleCode [List.replicate P true, e]).length =
      P * (2 + 2 * B * κ) + 2 + 4 * B := by
    rw [hx]; simp [he]; ring
  have hp : pOf B κ (tupleCode [List.replicate P true, e]).length = P := by
    unfold pOf
    rw [hlen]
    generalize hQ : P * (2 + 2 * B * κ) = Q at hlen
    rw [show Q + 2 + 4 * B - 2 - 4 * B = Q by omega, ← hQ]
    exact Nat.mul_div_cancel P (by omega)
  refine ⟨hp, ?_⟩
  unfold eOf
  rw [hp, hx]
  apply List.drop_left'
  simp only [List.length_append, List.length_replicate, List.length_singleton, he]
  omega

theorem stack_le (P : ℕ) (c : CfgT M) (hc : Good M P c) (k : M.K) : (c.stk k).length ≤ P := by
  have : (c.stk k).length ≤ ∑ k, (c.stk k).length :=
    Finset.single_le_sum (f := fun k => (c.stk k).length) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ k)
  exact this.trans hc.2

theorem hM_correct [Finite (M.Γ M.k₁)] (P : ℕ) (c : CfgT M) (hc : Good M P c) :
    hM M (tupleCode [List.replicate P true, encCfg M P c]) = encCfg M P (stepTotal M c) := by
  obtain ⟨hp, he⟩ := parse (width M) (Fintype.card M.K) P (encCfg M P c)
    (by rw [encCfg_length]; rfl)
  set x := tupleCode [List.replicate P true, encCfg M P c] with hx
  have hmem : ∀ k, k ∈ kList M := fun k => by simp [kList]
  have hbody : bodyOf (width M) (Fintype.card M.K) x =
      (kList M).flatMap (fun k => cellsOf M P k (c.stk k)) := by
    unfold bodyOf
    rw [he, encCfg_eq]
    apply List.drop_left'
    simp [ucode_length]; ring
  have hrow : ∀ k, rowOf (width M) (Fintype.card M.K) (idxK M) x k = cellsOf M P k (c.stk k) := by
    intro k
    unfold rowOf
    rw [hp, hbody]
    exact listRow_flatMap _ _ (fun k => cellsOf_length M P k _) _ k (hmem k)
  have htr : ∀ k, ((cellsOf M P k (c.stk k)) ++
      List.replicate (width M * dM M) false).take (width M * dM M) =
      cellsOf M (dM M) k ((trunc M c).stk k) := by
    intro k
    have h1 : cellsOf M (dM M) k ((trunc M c).stk k) = cellsOf M (dM M) k (c.stk k) := by
      unfold cellsOf trunc
      apply List.flatMap_congr
      intro i hi
      rw [List.getElem?_take_of_lt (List.mem_range.mp hi)]
    rw [h1, cellsOf_eq, cellsOf_eq]
    have hX := bitsOf_length M k (c.stk k)
    have hS := stack_le M P c hc k
    have hXl : (bitsOf M k (c.stk k)).length ≤ width M * P := by
      rw [hX]; exact Nat.mul_le_mul_left _ hS
    rw [List.take_append (l₁ := bitsOf M k (c.stk k)),
      List.take_of_length_le hXl, List.take_replicate, List.append_assoc, ← List.replicate_add]
    exact take_append_rep _ _ (by omega)
  have hkey : keyOf (width M) (Fintype.card M.K) (dM M) (kList M) (idxK M) x =
      encCfg M (dM M) (trunc M c) := by
    unfold keyOf
    simp only [hrow, htr]
    rw [he, encCfg_eq M P c, encCfg_eq M (dM M) (trunc M c)]
    have h2 : (ucode (width M) (labIdx M c.l) ++ ucode (width M) (stIdx M c.var) ++
        (kList M).flatMap (fun k => cellsOf M P k (c.stk k))).take (2 * width M) =
        ucode (width M) (labIdx M c.l) ++ ucode (width M) (stIdx M c.var) := by
      rw [List.take_append_of_le_length (by simp [ucode_length]; omega),
        List.take_of_length_le (by simp [ucode_length]; omega)]
    rw [h2]
    rfl
  have hgood : GoodT M (dM M) (trunc M c) :=
    ⟨fun k γ hγ => hc.1 k γ (List.mem_of_mem_take hγ), fun k => by simp [trunc]⟩
  have hdec : decodeKey M (encCfg M (dM M) (trunc M c)) = some (trunc M c) := by
    unfold decodeKey
    have hex : ∃ c' : CfgT M, GoodT M (dM M) c' ∧ encCfg M (dM M) c' = encCfg M (dM M) (trunc M c) :=
      ⟨trunc M c, hgood, rfl⟩
    rw [dif_pos hex]
    congr 1
    exact encCfg_inj' M _ _ _ (Classical.choose_spec hex).1 hgood (Classical.choose_spec hex).2
  have heff : effT M (encCfg M (dM M) (trunc M c)) =
      some (G M c.l c.var (fun k => (c.stk k).take (dM M))) := by
    simp only [effT, hdec, Option.map_some]
    rfl
  rw [stepTotal_eq]
  generalize hE : G M c.l c.var (fun k => (c.stk k).take (dM M)) = E at heff
  unfold hM hOut
  simp only [hp, hrow, hkey]
  simp only [labT, uT, aT, heff, Option.map_some, Option.getD_some]
  rw [encCfg_eq]
  simp only [Eff.apply, List.append_assoc]
  congr 2
  apply List.flatMap_congr
  intro k _
  have hXl : (bitsOf M k (c.stk k)).length ≤ width M * P := by
    rw [bitsOf_length]; exact Nat.mul_le_mul_left _ (stack_le M P c hc k)
  rw [cellsOf_eq M P k (E.u k ++ _), bitsOf_append_drop, cellsOf_eq M P k (c.stk k),
    ← List.append_assoc (bitsOf M k (E.u k)), block_eq _ _ _ _ hXl]

end Machine

end ArcKayles192.PSPACE.QBFH.StepNF
end

section
namespace ArcKayles192.PSPACE.QBFH.StepNF
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

theorem bounded_lookup {β : Type} {encB : β ↪ List Bool} (C : ℕ) (g : List Bool → β)
    {key : List Bool → List Bool} (hkey : ComputableTidilyInPolyTime key encBits encBits)
    (hlen : ∀ x, (key x).length ≤ C) :
    ComputableTidilyInPolyTime (fun x => g (key x)) encBits encB := by
  have : Finite {l : List Bool // l.length ≤ C} := (List.finite_length_le Bool C).to_subtype
  let encS : {l : List Bool // l.length ≤ C} ↪ List Bool :=
    (Function.Embedding.subtype _).trans encBits
  have h1 : ComputableTidilyInPolyTime (fun x => (⟨key x, hlen x⟩ : {l : List Bool // l.length ≤ C}))
      encBits encS := hkey
  have h2 : ComputableTidilyInPolyTime (fun s : {l : List Bool // l.length ≤ C} => g s.1)
      encS encB := ComputableTidilyInPolyTime.of_finite _
  exact h2.comp h1

theorem bitsFlatMapConst {γ ι : Type} {encIn : γ ↪ List Bool} (l : List ι)
    {f : γ → ι → List Bool}
    (hf : ∀ i ∈ l, ComputableTidilyInPolyTime (fun x => f x i) encIn encBits) :
    ComputableTidilyInPolyTime (fun x => l.flatMap (f x)) encIn encBits := by
  have h := flatMapConst (encB := encBool) (encIn := encIn) l
    (fun i hi => bitsToList.comp (hf i hi))
  exact listToBits.comp h

theorem usub {γ : Type} {encIn : γ ↪ List Bool} {f g : γ → ℕ}
    (hf : ComputableTidilyInPolyTime f encIn encUnary)
    (hg : ComputableTidilyInPolyTime g encIn encUnary) :
    ComputableTidilyInPolyTime (fun x => f x - g x) encIn encUnary := unary_sub.comp (hf.prod hg)

theorem umul {γ : Type} {encIn : γ ↪ List Bool} {f g : γ → ℕ}
    (hf : ComputableTidilyInPolyTime f encIn encUnary)
    (hg : ComputableTidilyInPolyTime g encIn encUnary) :
    ComputableTidilyInPolyTime (fun x => f x * g x) encIn encUnary := unary_mul.comp (hf.prod hg)

theorem uadd {γ : Type} {encIn : γ ↪ List Bool} {f g : γ → ℕ}
    (hf : ComputableTidilyInPolyTime f encIn encUnary)
    (hg : ComputableTidilyInPolyTime g encIn encUnary) :
    ComputableTidilyInPolyTime (fun x => f x + g x) encIn encUnary := unary_add.comp (hf.prod hg)

section
variable {ι : Type} (B κ dM : ℕ) (Kl : List ι) (idx : ι → ℕ)

theorem len_poly : ComputableTidilyInPolyTime (fun x : List Bool => x.length) encBits encUnary :=
  length_bits

theorem pOf_poly :
    ComputableTidilyInPolyTime (fun x : List Bool => pOf B κ x.length) encBits encUnary := by
  unfold pOf
  exact (unary_div_const (2 + 2 * B * κ)).comp
    (usub (usub (len_poly) (const 2)) (const (4 * B)))

theorem eOf_poly : ComputableTidilyInPolyTime (eOf B κ) encBits encBits := by
  unfold eOf
  exact bitsDropWithInput id'
    (usub len_poly (umul (const B)
      (uadd (const 2) (umul (const κ) (pOf_poly B κ)))))

theorem bodyOf_poly : ComputableTidilyInPolyTime (bodyOf B κ) encBits encBits := by
  unfold bodyOf
  exact bitsDropWithInput (eOf_poly B κ) (const (2 * B))

theorem rowOf_poly (i : ι) :
    ComputableTidilyInPolyTime (fun x => rowOf B κ idx x i) encBits encBits := by
  unfold rowOf
  exact bitsRowWithInput (umul (const B) (pOf_poly B κ)) (const (idx i)) (bodyOf_poly B κ)

theorem keyOf_poly : ComputableTidilyInPolyTime (keyOf B κ dM Kl idx) encBits encBits := by
  unfold keyOf
  refine bitsAppend (bitsTakeWithInput (eOf_poly B κ) (const (2 * B))) ?_
  refine bitsFlatMapConst Kl (fun i _ => ?_)
  exact bitsTakeWithInput
    (bitsAppend (rowOf_poly B κ idx i) ((bitsReplicate false).comp (const (B * dM))))
    (const (B * dM))

theorem hOut_poly (labT : List Bool → List Bool) (uT : List Bool → ι → List Bool)
    (aT : List Bool → ι → ℕ) :
    ComputableTidilyInPolyTime (hOut B κ dM Kl idx labT uT aT) encBits encBits := by
  have hk := keyOf_poly B κ dM Kl idx
  have hlen := keyOf_length_le B κ dM Kl idx
  unfold hOut
  refine bitsAppend (bounded_lookup _ labT hk hlen) ?_
  refine bitsFlatMapConst Kl (fun i _ => ?_)
  have hW : ComputableTidilyInPolyTime (fun x : List Bool => B * pOf B κ x.length)
      encBits encUnary := umul (const B) (pOf_poly B κ)
  exact bitsTakeWithInput
    (bitsAppend
      (bitsAppend (bounded_lookup _ (fun key => uT key i) hk hlen)
        (bitsDropWithInput (rowOf_poly B κ idx i)
          (umul (const B) (bounded_lookup (encB := encUnary) _ (fun key => aT key i) hk hlen))))
      ((bitsReplicate false).comp hW))
    hW

end

theorem polyTime_of_tidy' {f : List Bool → List Bool}
    (h : ComputableTidilyInPolyTime f encBits encBits) : AMRangeAvoid.Characterization.PolyTime f :=
  Turing.MultiTapeTM.computableInPolyTime_to_tm2
    (computableInPolyTime_iff_computableTidilyInPolyTime.mpr h)

theorem hM_polyTime (M : Turing.FinTM2) : AMRangeAvoid.Characterization.PolyTime (hM M) :=
  polyTime_of_tidy' (hOut_poly _ _ _ _ _ _ _ _)

end ArcKayles192.PSPACE.QBFH.StepNF
end

section
namespace ArcKayles192.PSPACE.QBFH
open Turing AMRangeAvoid.Characterization

theorem step_polytime (M : FinTM2) [Finite (M.Γ M.k₁)] :
    ∃ h : Bits → Bits, PolyTime h ∧ ∀ (P : ℕ) (c : CfgT M), Good M P c →
      Good M P (stepTotal M c) →
      h (tupleCode [List.replicate P true, encCfg M P c]) = encCfg M P (stepTotal M c) := by
  exact ⟨StepNF.hM M, StepNF.hM_polyTime M, fun P c hc _ => StepNF.hM_correct M P c hc⟩

end ArcKayles192.PSPACE.QBFH
end


open ArcKayles192.PSPACE.QBFH Turing AMRangeAvoid.Characterization

theorem solution (M : FinTM2) [Finite (M.Γ M.k₁)] :
    ∃ h : Bits → Bits, PolyTime h ∧ ∀ (P : ℕ) (c : CfgT M), Good M P c →
      Good M P (stepTotal M c) →
      h (tupleCode [List.replicate P true, encCfg M P c]) = encCfg M P (stepTotal M c) :=
  ArcKayles192.PSPACE.QBFH.step_polytime M
