-- Prove2me | solution 1 for IOM.eq_24
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-27T21:07:32.119259+00:00
-- url     : https://prove2.me/submissions/d163145f-2796-4629-83d2-1f0b34f89a94

import Definitions.hex_98.hex_24.Def_IOM_GCM
import Theorems.hex_8a.hex_67.Thm_IOM_fundamental_lemma
import Mathlib.Data.Set.Finite.List
set_option maxRecDepth 100000
namespace IOM.L2
open IOM
open IOM

/-! ## int, str, blocks -/

theorem foldl_int (l : Bits) (acc : ℕ) :
    l.foldl (fun acc b => 2 * acc + b.toNat) acc = acc * 2 ^ l.length + int l := by
  induction l generalizing acc with
  | nil => simp [int]
  | cons b t ih =>
    have h1 : int (b :: t) = b.toNat * 2 ^ t.length + int t := by
      unfold int
      simp only [List.foldl_cons]
      rw [ih, ih]; simp
    rw [List.foldl_cons, ih, h1]; simp only [List.length_cons, pow_succ]
    have : 2 * acc * 2 ^ t.length = acc * (2 ^ t.length * 2) := by ring
    ring

theorem int_cons (b : Bool) (t : Bits) : int (b :: t) = b.toNat * 2 ^ t.length + int t := by
  unfold int
  simp only [List.foldl_cons]
  rw [foldl_int]; simp [int]

theorem int_lt (l : Bits) : int l < 2 ^ l.length := by
  induction l with
  | nil => simp [int]
  | cons b t ih =>
    rw [int_cons, List.length_cons, pow_succ]
    cases b <;> simp <;> omega

theorem int_testBit (l : Bits) : ∀ i (hi : i < l.length),
    (int l).testBit (l.length - 1 - i) = l[i] := by
  induction l with
  | nil => intro i hi; simp at hi
  | cons b t ih =>
    intro i hi
    have hlt := int_lt t
    rw [int_cons, Nat.mul_comm, Nat.testBit_two_pow_mul_add _ hlt]
    simp only [List.length_cons]
    cases i with
    | zero =>
      have : ¬ (t.length + 1 - 1 - 0 < t.length) := by omega
      rw [if_neg this]
      have : t.length + 1 - 1 - 0 - t.length = 0 := by omega
      rw [this]; cases b <;> simp
    | succ k =>
      have h1 : t.length + 1 - 1 - (k + 1) < t.length := by simp at hi; omega
      rw [if_pos h1]
      have := ih k (by simp at hi; omega)
      have e : t.length + 1 - 1 - (k + 1) = t.length - 1 - k := by omega
      have e' : t.length - (k + 1) = t.length - 1 - k := by omega
      simpa [e, e'] using this

theorem int_inj (a b : Bits) (hl : a.length = b.length) (h : int a = int b) : a = b := by
  apply List.ext_getElem hl
  intro i h1 h2
  have e1 := int_testBit a i h1
  have e2 := int_testBit b i h2
  rw [← e1, ← e2, h, hl]

theorem length_toBits (x : Block) : x.toBits.length = 128 := by unfold Block.toBits; exact List.length_ofFn

theorem getElem_toBits (x : Block) (i : ℕ) (hi : i < x.toBits.length) :
    x.toBits[i] = x.getMsbD i := by
  change (List.ofFn fun i : Fin 128 => x.getMsbD i)[i]'hi = _
  exact List.getElem_ofFn ..

theorem int_toBits (x : Block) : int x.toBits = x.toNat := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < 128
  · have h1 : 127 - k < x.toBits.length := by rw [length_toBits]; omega
    have := int_testBit x.toBits (127 - k) h1
    rw [length_toBits, getElem_toBits, BitVec.getMsbD_eq_getLsbD] at this
    have e : 128 - 1 - (127 - k) = k := by omega
    rw [e] at this
    rw [this]
    have h128 : 127 - k < 128 := by omega
    simp [h128]
    rfl
  · have := int_lt x.toBits
    rw [length_toBits] at this
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le this (Nat.pow_le_pow_right (by norm_num) (by omega)))]
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by norm_num) (by omega)))]

theorem ofBits_toBits (x : Block) : Block.ofBits x.toBits = x := by
  unfold Block.ofBits
  rw [int_toBits]; simp

theorem toBits_ofBits (X : Bits) (hX : X.length = 128) : (Block.ofBits X).toBits = X := by
  apply int_inj _ _ (by rw [length_toBits, hX])
  rw [int_toBits]
  unfold Block.ofBits
  simp only [BitVec.toNat_ofNat]
  have := int_lt X
  rw [hX] at this
  exact Nat.mod_eq_of_lt this

theorem length_xorBits (X Y : Bits) : (xorBits X Y).length = min X.length Y.length := by
  simp [xorBits]

/-! ## inc -/

end IOM.L2

namespace IOM.E24
open IOM IOM.L2

/-! ## uniform functions and lazy sampling -/

set_option linter.constructorNameAsVariable false in
theorem card_upd (I : Block) (g : Block → Block) (S : Block) :
    (Finset.univ.filter fun ρ : Block → Block => g = Function.update ρ I S).card =
      if g I = S then Fintype.card Block else 0 := by
  split_ifs with h
  · apply Finset.card_bij (fun ρ _ => ρ I)
    · intros; exact Finset.mem_univ _
    · intro a ha b hb hab
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      funext x
      by_cases hx : x = I
      · subst hx; exact hab
      · have h1 := congrFun ha x
        have h2 := congrFun hb x
        simp only [Function.update_of_ne hx] at h1 h2
        rw [← h1, ← h2]
    · intro b _
      refine ⟨Function.update g I b, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        funext x
        by_cases hx : x = I
        · subst hx; simp [h]
        · simp [Function.update_of_ne hx]
      · simp
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro ρ _ hρ
    apply h
    rw [hρ]; simp

set_option linter.constructorNameAsVariable false in
theorem upd_uniform (I : Block) :
    (randBlock.bind fun S => randFunc.map fun ρ => Function.update ρ I S) = randFunc := by
  ext g
  rw [PMF.bind_apply]
  simp only [PMF.map_apply, randBlock, randFunc, PMF.uniformOfFintype_apply]
  have hN0 : (Fintype.card Block : ENNReal) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hNt : (Fintype.card Block : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hc : ∀ S : Block, (∑' ρ : Block → Block, if g = Function.update ρ I S then
      ((Fintype.card (Block → Block) : ENNReal))⁻¹ else 0) =
      if g I = S then (Fintype.card Block : ENNReal) * ((Fintype.card (Block → Block) : ENNReal))⁻¹ else 0 := by
    intro S
    rw [tsum_fintype, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, card_upd]
    by_cases h : g I = S
    · simp only [if_pos h, nsmul_eq_mul]
    · simp only [if_neg h, zero_nsmul]
  simp only [hc]
  generalize ((Fintype.card (Block → Block) : ENNReal))⁻¹ = M
  generalize (Fintype.card Block : ENNReal) = N at *
  rw [tsum_fintype]
  simp only [mul_ite, mul_zero]
  rw [Finset.sum_ite_eq (Finset.univ) (g I)]
  simp only [Finset.mem_univ, if_true]
  rw [← mul_assoc, ENNReal.inv_mul_cancel hN0 hNt, one_mul]

/-! ## tables -/

def tlook : List (Block × Block) → Block → Option Block
  | [], _ => none
  | (a, b) :: t, x => if a = x then some b else tlook t x

theorem tlook_none_iff (T : List (Block × Block)) (x : Block) : tlook T x = none ↔ x ∉ T.map Prod.fst := by
  induction T with
  | nil => simp [tlook]
  | cons p t ih =>
    obtain ⟨a, b⟩ := p
    simp only [tlook, List.map_cons, List.mem_cons]
    by_cases h : a = x
    · simp [h]
    · simp [h, ih, Ne.symm h]

theorem tlook_isSome_iff (T : List (Block × Block)) (x : Block) : (tlook T x).isSome ↔ x ∈ T.map Prod.fst := by
  rw [← not_iff_not, Option.not_isSome_iff_eq_none, tlook_none_iff]

noncomputable def override (T : List (Block × Block)) (ρ : Block → Block) : Block → Block :=
  fun x => (tlook T x).getD (ρ x)

noncomputable def Wtab (T : List (Block × Block)) : PMF (Block → Block) := randFunc.map (override T)

theorem override_cons (I S : Block) (T : List (Block × Block)) (hI : I ∉ T.map Prod.fst) (ρ : Block → Block) :
    override ((I, S) :: T) ρ = override T (Function.update ρ I S) := by
  funext x
  have hn := (tlook_none_iff T I).2 hI
  by_cases hx : x = I
  · subst hx; simp [override, tlook, hn]
  · simp only [override, tlook, Function.update_of_ne hx]
    rw [if_neg (Ne.symm hx)]

theorem lazy_split (T : List (Block × Block)) (I : Block) (hI : I ∉ T.map Prod.fst) :
    Wtab T = randBlock.bind fun S => Wtab ((I, S) :: T) := by
  have h1 : (fun S => Wtab ((I, S) :: T)) = fun S => (randFunc.map fun ρ => Function.update ρ I S).map (override T) := by
    funext S
    unfold Wtab
    rw [PMF.map_comp]
    congr 1
    funext ρ
    exact override_cons I S T hI ρ
  rw [h1, ← PMF.map_bind, upd_uniform]
  rfl

end IOM.E24

namespace IOM.E24
open IOM IOM.L2

noncomputable def g1Step (st : List (Block × Block) × Bool × List Block) (I : Block) :
    PMF (List (Block × Block) × Bool × List Block) :=
  match tlook st.1 I with
  | some v => PMF.pure (st.1, true, st.2.2 ++ [v])
  | none => randBlock.bind fun S => PMF.pure ((I, S) :: st.1, st.2.1, st.2.2 ++ [S])

theorem LW (Is : List Block) : ∀ (F : List (Block × Block)) (b : Bool) (acc : List Block),
    Wtab F = (Is.foldlM g1Step (F, b, acc)).bind fun st => Wtab st.1 := by
  induction Is with
  | nil => intro F b acc; show _ = (PMF.pure (F, b, acc)).bind _; rw [PMF.pure_bind]
  | cons I tl ih =>
    intro F b acc
    rw [List.foldlM_cons]
    show _ = ((g1Step (F, b, acc) I).bind fun st' => tl.foldlM g1Step st').bind _
    rw [PMF.bind_bind]
    have key : (fun st' => (tl.foldlM g1Step st').bind fun st => Wtab st.1) = fun st' => Wtab st'.1 :=
      funext fun st' => (ih st'.1 st'.2.1 st'.2.2).symm
    simp only [key]
    rcases h : tlook F I with _ | v
    · simp only [g1Step, h]
      rw [PMF.bind_bind]
      simp only [PMF.pure_bind]
      exact lazy_split F I ((tlook_none_iff F I).1 h)
    · simp only [g1Step, h, PMF.pure_bind]

theorem fold_mono (step : (List (Block × Block) × Bool × List Block) → Block →
      PMF (List (Block × Block) × Bool × List Block))
    (hstep : ∀ st I, ∀ a ∈ (step st I).support, st.2.1 = true → a.2.1 = true) (Is : List Block) :
    ∀ st z, z ∈ (Is.foldlM step st).support → st.2.1 = true → z.2.1 = true := by
  induction Is with
  | nil =>
    intro st z hz hb
    have hz' : z ∈ (PMF.pure st).support := hz
    rw [PMF.support_pure, Set.mem_singleton_iff] at hz'
    subst hz'; exact hb
  | cons I tl ih =>
    intro st z hz hb
    rw [List.foldlM_cons] at hz
    have hz' : z ∈ ((step st I).bind fun st' => tl.foldlM step st').support := hz
    rw [PMF.mem_support_bind_iff] at hz'
    obtain ⟨a, ha, hz2⟩ := hz'
    exact ih a z hz2 (hstep st I a ha hb)

theorem g0Step_mono : ∀ st I, ∀ a ∈ (g0Step st I).support, st.2.1 = true → a.2.1 = true := by
  intro st I a ha hb
  simp only [g0Step, PMF.mem_support_bind_iff, PMF.support_pure, Set.mem_singleton_iff] at ha
  obtain ⟨S, -, rfl⟩ := ha
  simp [hb]

theorem g1Step_mono : ∀ st I, ∀ a ∈ (g1Step st I).support, st.2.1 = true → a.2.1 = true := by
  intro st I a ha hb
  unfold g1Step at ha
  rcases h : tlook st.1 I with _ | v
  · rw [h] at ha
    simp only [PMF.mem_support_bind_iff, PMF.support_pure, Set.mem_singleton_iff] at ha
    obtain ⟨S, -, rfl⟩ := ha
    exact hb
  · rw [h] at ha
    simp only [PMF.support_pure, Set.mem_singleton_iff] at ha
    subst ha; rfl

theorem g1_fold (Is : List Block) : ∀ (F0 : List (Block × Block)) (b0 : Bool) (acc0 : List Block)
    (z : List (Block × Block) × Bool × List Block), z ∈ (Is.foldlM g1Step (F0, b0, acc0)).support →
      (∀ J ∈ F0.map Prod.fst, tlook z.1 J = tlook F0 J) ∧ (∀ I ∈ Is, (tlook z.1 I).isSome) ∧
      z.2.2 = acc0 ++ Is.map (fun I => (tlook z.1 I).getD 0) := by
  induction Is with
  | nil =>
    intro F0 b0 acc0 z hz
    have hz' : z ∈ (PMF.pure (F0, b0, acc0)).support := hz
    rw [PMF.support_pure, Set.mem_singleton_iff] at hz'
    subst hz'
    simp
  | cons I tl ih =>
    intro F0 b0 acc0 z hz
    rw [List.foldlM_cons] at hz
    have hz' : z ∈ ((g1Step (F0, b0, acc0) I).bind fun st => tl.foldlM g1Step st).support := hz
    rw [PMF.mem_support_bind_iff] at hz'
    obtain ⟨st, hst, hz2⟩ := hz'
    rcases h : tlook F0 I with _ | v
    · simp only [g1Step, h, PMF.mem_support_bind_iff, PMF.support_pure, Set.mem_singleton_iff] at hst
      obtain ⟨S, -, rfl⟩ := hst
      obtain ⟨c1, c2, c3⟩ := ih _ _ _ z hz2
      have hI : I ∉ F0.map Prod.fst := (tlook_none_iff F0 I).1 h
      have hlI : tlook z.1 I = some S := by
        rw [c1 I (by simp)]; simp [tlook]
      refine ⟨?_, ?_, ?_⟩
      · intro J hJ
        have hJI : I ≠ J := fun e => hI (e ▸ hJ)
        rw [c1 J (by simp [hJ])]; simp [tlook, hJI]
      · intro J hJ
        rcases List.mem_cons.1 hJ with rfl | hJ
        · rw [hlI]; rfl
        · exact c2 J hJ
      · rw [c3]; simp [hlI]
    · simp only [g1Step, h, PMF.support_pure, Set.mem_singleton_iff] at hst
      subst hst
      obtain ⟨c1, c2, c3⟩ := ih _ _ _ z hz2
      have hI : I ∈ F0.map Prod.fst := (tlook_isSome_iff F0 I).1 (by rw [h]; rfl)
      refine ⟨c1, ?_, ?_⟩
      · intro J hJ
        rcases List.mem_cons.1 hJ with rfl | hJ
        · rw [c1 J hI, h]; rfl
        · exact c2 J hJ
      · have := c1 I hI
        rw [c3]; simp [this, h]

end IOM.E24

namespace IOM.E24
open IOM IOM.L2

noncomputable def Cn (L : Block) (x : Bits × Bits × Bits) : List Block :=
  (List.range (blockLen 128 x.2.2 + 1)).map fun j => inc^[j] (initCounter L x.1)

noncomputable def replyOf (τ : ℕ) (L : Block) (x : Bits × Bits × Bits) (vs : List Block) : Bits × Bits :=
  let C := xorBits x.2.2 (msb x.2.2.length ((vs.drop 1).map Block.toBits).flatten)
  (C, msb τ ((vs.headD 0 ^^^ ghash L x.2.1 C).toBits))

theorem gcmEnc_eq (τ : ℕ) (E : Block → Block) (x : Bits × Bits × Bits) :
    gcmEnc τ E x.1 x.2.1 x.2.2 = replyOf τ (E 0) x ((Cn (E 0) x).map E) := by
  have hd : ((Cn (E 0) x).map E).drop 1 = ctr E (initCounter (E 0) x.1) (blockLen 128 x.2.2) := by
    unfold Cn ctr
    rw [List.range_succ_eq_map]
    simp only [List.map_cons, List.drop_succ_cons, List.drop_zero, List.map_map, Function.comp_def,
      Function.iterate_succ_apply]
  have hh : ((Cn (E 0) x).map E).headD 0 = E (initCounter (E 0) x.1) := by
    unfold Cn
    rw [List.range_succ_eq_map]
    simp
  unfold gcmEnc replyOf
  simp only [hd, hh]

noncomputable def orc (step : (List (Block × Block) × Bool × List Block) → Block →
      PMF (List (Block × Block) × Bool × List Block))
    (τ : ℕ) (s : G0State) (x : Bits × Bits × Bits) : PMF ((Bits × Bits) × G0State) :=
  let I0 := initCounter s.L x.1
  let Is := (List.range (blockLen 128 x.2.2 + 1)).map fun j => inc^[j] I0
  (Is.foldlM step (s.F, s.bad, [])).bind fun st =>
    let C := xorBits x.2.2 (msb x.2.2.length (((st.2.2.drop 1).map Block.toBits).flatten))
    let T := msb τ ((st.2.2.headD 0 ^^^ ghash s.L x.2.1 C).toBits)
    PMF.pure ((C, T), { L := s.L, F := st.1, bad := st.2.1, counters := s.counters ++ [Is] })

theorem g0Oracle_eq (τ : ℕ) : g0Oracle τ = orc g0Step τ := rfl

theorem orc_eq (step) (τ : ℕ) (s : G0State) (x : Bits × Bits × Bits) :
    orc step τ s x = ((Cn s.L x).foldlM step (s.F, s.bad, [])).bind fun st =>
      PMF.pure (replyOf τ s.L x st.2.2, { L := s.L, F := st.1, bad := st.2.1, counters := s.counters ++ [Cn s.L x] }) := rfl

/-! ## run lemmas -/

theorem run_ret {Q R : Type} (O : Q → PMF R) (b : Bool) : (OracleAdv.ret b : OracleAdv Q R).run O = PMF.pure b := by
  simp [OracleAdv.run, OracleAdv.runState, PMF.pure_map]

theorem run_sample {Q R : Type} (O : Q → PMF R) (p : PMF ℕ) (k : ℕ → OracleAdv Q R) :
    (OracleAdv.sample p k).run O = p.bind fun i => (k i).run O := by
  simp only [OracleAdv.run, OracleAdv.runState, PMF.map_bind]

theorem run_query {Q R : Type} (O : Q → PMF R) (x : Q) (k : R → OracleAdv Q R) :
    (OracleAdv.query x k).run O = (O x).bind fun r => (k r).run O := by
  simp only [OracleAdv.run, OracleAdv.runState, PMF.map_bind, PMF.bind_map]
  rfl

theorem bind_congr_support {α β : Type} (p : PMF α) (f g : α → PMF β) (h : ∀ a ∈ p.support, f a = g a) :
    p.bind f = p.bind g := by
  ext b
  rw [PMF.bind_apply, PMF.bind_apply]
  apply tsum_congr
  intro a
  by_cases ha : a ∈ p.support
  · rw [h a ha]
  · rw [(PMF.mem_support_iff p a).not.1 ha |> not_not.1]
    simp

theorem Wtab_bind {β : Type} (F : List (Block × Block)) (φ : (Block → Block) → PMF β) :
    (Wtab F).bind φ = randFunc.bind fun ρ0 => φ (override F ρ0) := by
  unfold Wtab; rw [PMF.bind_map]; rfl

theorem override_zero (F : List (Block × Block)) (L : Block) (h : tlook F 0 = some L) (ρ : Block → Block) :
    override F ρ 0 = L := by
  show (tlook F 0).getD (ρ 0) = L
  rw [h]; rfl

noncomputable def real (τ : ℕ) (F : List (Block × Block)) (A : PrivAdv) : PMF Bool :=
  (Wtab F).bind fun ρ => A.run (gcmOracle τ ρ)

noncomputable def lazy (τ : ℕ) (s : G0State) (A : PrivAdv) : PMF Bool :=
  (A.runState (orc g1Step τ) s).map Prod.fst

theorem real_lazy (τ : ℕ) : ∀ (A : PrivAdv) (s : G0State), tlook s.F 0 = some s.L →
    real τ s.F A = lazy τ s A := by
  intro A
  induction A with
  | ret b =>
    intro s hs
    unfold real lazy
    simp only [run_ret, PMF.bind_const, OracleAdv.runState, PMF.pure_map]
  | sample p k ih =>
    intro s hs
    unfold real lazy at *
    simp only [run_sample, OracleAdv.runState, PMF.map_bind]
    rw [PMF.bind_comm]
    congr 1; funext i
    exact ih i s hs
  | query x k ih =>
    intro s hs
    unfold real lazy
    have hR : (OracleAdv.query x k).runState (orc g1Step τ) s =
        (orc g1Step τ s x).bind fun rs => (k rs.1).runState (orc g1Step τ) rs.2 := rfl
    rw [hR, PMF.map_bind, orc_eq, PMF.bind_bind]
    simp only [PMF.pure_bind]
    have hL : (Wtab s.F).bind (fun ρ => (OracleAdv.query x k).run (gcmOracle τ ρ)) =
        (Wtab s.F).bind fun ρ => (k (replyOf τ s.L x ((Cn s.L x).map ρ))).run (gcmOracle τ ρ) := by
      rw [Wtab_bind, Wtab_bind]
      congr 1; funext ρ0
      rw [run_query]
      simp only [gcmOracle, PMF.pure_bind]
      rw [gcmEnc_eq, override_zero s.F s.L hs]
    rw [hL, LW (Cn s.L x) s.F s.bad [], PMF.bind_bind]
    apply bind_congr_support
    intro st hst
    obtain ⟨c1, c2, c3⟩ := g1_fold _ _ _ _ _ hst
    have hv : ∀ ρ0 : Block → Block, (Cn s.L x).map (override st.1 ρ0) = st.2.2 := by
      intro ρ0
      rw [c3, List.nil_append]
      apply List.map_congr_left
      intro I hI
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (c2 I hI)
      simp [override, hv]
    have e1 : (Wtab st.1).bind (fun ρ => (k (replyOf τ s.L x ((Cn s.L x).map ρ))).run (gcmOracle τ ρ)) =
        real τ st.1 (k (replyOf τ s.L x st.2.2)) := by
      unfold real
      rw [Wtab_bind, Wtab_bind]
      congr 1; funext ρ0
      rw [hv]
    rw [e1]
    have hz : tlook st.1 0 = some s.L := by
      have h0 : (0 : Block) ∈ s.F.map Prod.fst := (tlook_isSome_iff _ _).1 (by rw [hs]; rfl)
      rw [c1 0 h0, hs]
    exact ih _ { L := s.L, F := st.1, bad := st.2.1, counters := s.counters ++ [Cn s.L x] } hz

end IOM.E24

namespace IOM.E24
open IOM IOM.L2

noncomputable def g1Run (τ : ℕ) (A : PrivAdv) : PMF (Bool × G0State) :=
  randBlock.bind fun L => A.runState (orc g1Step τ) ⟨L, [(0, L)], false, []⟩

theorem Wtab_nil : Wtab [] = randFunc := by
  unfold Wtab
  have : override [] = (id : (Block → Block) → Block → Block) := by
    funext ρ x; simp [override, tlook]
  rw [this, PMF.map_id]

theorem A_eq (τ : ℕ) (A : PrivAdv) :
    (randFunc.bind fun E => A.run (gcmOracle τ E)) = (g1Run τ A).map Prod.fst := by
  have h1 : randFunc = randBlock.bind fun L => Wtab [(0, L)] := by
    rw [← Wtab_nil]; exact lazy_split [] 0 (by simp)
  rw [h1, PMF.bind_bind]
  unfold g1Run
  rw [PMF.map_bind]
  congr 1; funext L
  have := real_lazy τ A ⟨L, [(0, L)], false, []⟩ (by simp [tlook])
  exact this

theorem step_eq (st : List (Block × Block) × Bool × List Block) (I : Block) (z : List (Block × Block) × Bool × List Block)
    (hz : z.2.1 = false) : g1Step st I z = g0Step st I z := by
  rcases h : tlook st.1 I with _ | v
  · have hI : I ∉ st.1.map Prod.fst := (tlook_none_iff _ _).1 h
    have : g1Step st I = g0Step st I := by
      simp only [g1Step, g0Step, h, hI, decide_false, Bool.or_false]
    rw [this]
  · have hI : I ∈ st.1.map Prod.fst := (tlook_isSome_iff _ _).1 (by rw [h]; rfl)
    have e1 : g1Step st I z = 0 := by
      simp only [g1Step, h]
      apply PMF.pure_apply_of_ne
      intro e; rw [e] at hz; simp at hz
    have e0 : g0Step st I z = 0 := by
      rw [PMF.apply_eq_zero_iff]
      simp only [g0Step, PMF.mem_support_bind_iff, PMF.support_pure, Set.mem_singleton_iff, not_exists, not_and]
      intro S _ e; rw [e] at hz; simp [hI] at hz
    rw [e1, e0]

theorem fold_eq (Is : List Block) : ∀ (st z : List (Block × Block) × Bool × List Block), z.2.1 = false →
    Is.foldlM g1Step st z = Is.foldlM g0Step st z := by
  induction Is with
  | nil => intro st z hz; rfl
  | cons I tl ih =>
    intro st z hz
    rw [List.foldlM_cons, List.foldlM_cons]
    show ((g1Step st I).bind fun a => tl.foldlM g1Step a) z = ((g0Step st I).bind fun a => tl.foldlM g0Step a) z
    rw [PMF.bind_apply, PMF.bind_apply]
    apply tsum_congr
    intro a
    by_cases ha : a.2.1 = true
    · have h1 : tl.foldlM g1Step a z = 0 := by
        rw [PMF.apply_eq_zero_iff]
        intro hs
        have := fold_mono g1Step g1Step_mono tl a z hs ha
        rw [hz] at this; exact absurd this (by simp)
      have h0 : tl.foldlM g0Step a z = 0 := by
        rw [PMF.apply_eq_zero_iff]
        intro hs
        have := fold_mono g0Step g0Step_mono tl a z hs ha
        rw [hz] at this; exact absurd this (by simp)
      rw [h1, h0]; simp
    · have ha' : a.2.1 = false := by simpa using ha
      rw [step_eq st I a ha', ih a z hz]

theorem orc_eq_of_not_bad (τ : ℕ) (s : G0State) (x : Bits × Bits × Bits) (r : Bits × Bits) (s' : G0State)
    (hs' : s'.bad = false) : orc g1Step τ s x (r, s') = orc g0Step τ s x (r, s') := by
  rw [orc_eq, orc_eq]
  show (((Cn s.L x).foldlM g1Step (s.F, s.bad, [])).bind _) _ = (((Cn s.L x).foldlM g0Step (s.F, s.bad, [])).bind _) _
  rw [PMF.bind_apply, PMF.bind_apply]
  apply tsum_congr
  intro st
  by_cases h : (r, s') = (replyOf τ s.L x st.2.2, ({ L := s.L, F := st.1, bad := st.2.1, counters := s.counters ++ [Cn s.L x] } : G0State))
  · have hb : st.2.1 = false := by
      have := congrArg (fun p => p.2.bad) h
      simpa [hs'] using this.symm
    rw [fold_eq _ _ st hb]
  · rw [PMF.pure_apply_of_ne _ _ h]; simp

theorem orc_absorb (step) (hstep : ∀ st I, ∀ a ∈ (step st I).support, st.2.1 = true → a.2.1 = true)
    (τ : ℕ) (s : G0State) (x : Bits × Bits × Bits) (r : Bits × Bits) (s' : G0State)
    (hs : s.bad = true) (h : (r, s') ∈ (orc step τ s x).support) : s'.bad = true := by
  rw [orc_eq] at h
  have h' : (r, s') ∈ (((Cn s.L x).foldlM step (s.F, s.bad, [])).bind _).support := h
  rw [PMF.mem_support_bind_iff] at h'
  obtain ⟨st, hst, h2⟩ := h'
  rw [PMF.support_pure, Set.mem_singleton_iff] at h2
  have := fold_mono step hstep _ _ st hst hs
  have e := congrArg (fun p => p.2.bad) h2
  simp only at e
  rw [e]; exact this

theorem B_bound (τ : ℕ) (A : PrivAdv) :
    prOne ((g1Run τ A).map Prod.fst) - prOne ((g0Run τ A).map Prod.fst) ≤ prG0 τ A (fun s => s.bad = true) := by
  let μ0 : PMF G0State := randBlock.bind fun L => PMF.pure ⟨L, [(0, L)], false, []⟩
  have hG : (μ0.bind fun s => A.runState (orc g1Step τ) s) = g1Run τ A := by
    unfold g1Run; rw [PMF.bind_bind]; simp only [PMF.pure_bind]
  have hH : (μ0.bind fun s => A.runState (orc g0Step τ) s) = g0Run τ A := by
    unfold g0Run; rw [PMF.bind_bind]; simp only [PMF.pure_bind]; rfl
  have := IOM.fundamental_lemma (Q := Bits × Bits × Bits) (R := Bits × Bits) (S := G0State)
    (fun s => s.bad) μ0 μ0 (orc g1Step τ) (orc g0Step τ) (fun _ _ => rfl)
    (fun s x r s' hs hs' => orc_eq_of_not_bad τ s x r s' hs')
    (fun s x r s' hs h => orc_absorb g1Step g1Step_mono τ s x r s' hs h)
    (fun s x r s' hs h => orc_absorb g0Step g0Step_mono τ s x r s' hs h) A
  rw [hG, hH] at this
  obtain ⟨h1, h2⟩ := this
  unfold prG0
  rw [← h2]
  exact h1

end IOM.E24

namespace IOM.E24
open IOM IOM.L2

theorem card_block : Fintype.card Block = 2 ^ 128 := by
  rw [← FinEnum.card_eq_fintypeCard]; rfl

noncomputable def cb (ℓ : ℕ) : ENNReal := ((2 : ENNReal) ^ ℓ)⁻¹

theorem rb_apply (ℓ : ℕ) (u : Bits) : randBits ℓ u = if u.length = ℓ then cb ℓ else 0 := by
  unfold randBits
  rw [PMF.map_apply]
  simp only [PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  by_cases h : u.length = ℓ
  · subst h
    have hu : (List.ofFn fun i : Fin u.length => u[i]) = u := List.ofFn_getElem
    rw [if_pos rfl, tsum_eq_single (fun i : Fin u.length => u[i])]
    · rw [if_pos hu.symm]; simp [cb]
    · intro f hf
      rw [if_neg]
      intro e
      apply hf
      exact List.ofFn_injective (e.symm.trans hu.symm)
  · rw [if_neg h]
    apply ENNReal.tsum_eq_zero.2
    intro f
    rw [if_neg]
    intro e
    apply h
    rw [e, List.length_ofFn]

theorem rb_len (ℓ : ℕ) (u : Bits) (h : u ∈ (randBits ℓ).support) : u.length = ℓ := by
  rw [PMF.mem_support_iff, rb_apply] at h
  by_contra hne; rw [if_neg hne] at h; exact h rfl

theorem rb_ext (ℓ : ℕ) (p : PMF Bits) (h : ∀ u, p u = if u.length = ℓ then cb ℓ else 0) : p = randBits ℓ :=
  PMF.ext fun u => by rw [h, rb_apply]

theorem cb_add (a b : ℕ) : cb (a + b) = cb a * cb b := by
  unfold cb
  rw [pow_add, ENNReal.mul_inv (Or.inl (by simp)) (Or.inl (by simp))]

theorem rb_add (a b : ℕ) :
    randBits (a + b) = (randBits a).bind fun u => (randBits b).map (u ++ ·) := by
  ext w
  rw [PMF.bind_apply]
  simp only [PMF.map_apply, rb_apply]
  by_cases hw : w.length = a + b
  · rw [if_pos hw, tsum_eq_single (w.take a)]
    · have h1 : (w.take a).length = a := by simp [List.length_take]; omega
      rw [if_pos h1, tsum_eq_single (w.drop a)]
      · have h2 : (w.drop a).length = b := by simp [List.length_drop]; omega
        rw [if_pos h2, if_pos (List.take_append_drop a w).symm, cb_add]
      · intro v hv
        rw [if_neg]
        intro e
        apply hv
        have := congrArg (List.drop a) e
        rw [List.drop_left' h1] at this
        exact this.symm
    · intro u hu
      by_cases hl : u.length = a
      · rw [if_pos hl]
        have : (∑' v : Bits, if w = u ++ v then (if v.length = b then cb b else 0) else 0) = 0 := by
          apply ENNReal.tsum_eq_zero.2
          intro v
          rw [if_neg]
          intro e
          apply hu
          rw [e]; exact (List.take_left' hl).symm
        rw [this, mul_zero]
      · rw [if_neg hl, zero_mul]
  · rw [if_neg hw]
    symm
    apply ENNReal.tsum_eq_zero.2
    intro u
    by_cases hl : u.length = a
    · rw [if_pos hl]
      have : (∑' v : Bits, if w = u ++ v then (if v.length = b then cb b else 0) else 0) = 0 := by
        apply ENNReal.tsum_eq_zero.2
        intro v
        by_cases e1 : w = u ++ v
        · by_cases e2 : v.length = b
          · exfalso; apply hw; rw [e1, List.length_append, hl, e2]
          · simp [e1, e2]
        · simp [e1]
      rw [this, mul_zero]
    · rw [if_neg hl, zero_mul]

theorem rb_take (a b : ℕ) : (randBits (a + b)).map (List.take a) = randBits a := by
  rw [rb_add, PMF.map_bind]
  have : ∀ u ∈ (randBits a).support, ((randBits b).map (u ++ ·)).map (List.take a) = PMF.pure u := by
    intro u hu
    rw [PMF.map_comp]
    have : (List.take a ∘ (u ++ ·)) = Function.const Bits u := by
      funext v; simp [Function.comp, List.take_left' (rb_len a u hu)]
    rw [this, PMF.map_const]
  rw [bind_congr_support _ _ _ this, PMF.bind_pure]

end IOM.E24

namespace IOM.E24
open IOM IOM.L2

theorem rb_block : randBlock.map Block.toBits = randBits 128 := by
  refine rb_ext 128 _ fun u => ?_
  rw [PMF.map_apply]
  unfold randBlock
  simp only [PMF.uniformOfFintype_apply, card_block]
  by_cases h : u.length = 128
  · rw [if_pos h, tsum_eq_single (Block.ofBits u)]
    · rw [if_pos (toBits_ofBits u h).symm]; simp [cb]; norm_num
    · intro b hb
      rw [if_neg]
      intro e; apply hb
      have := congrArg Block.ofBits e
      rw [ofBits_toBits] at this; exact this.symm
  · rw [if_neg h]
    apply ENNReal.tsum_eq_zero.2
    intro b
    rw [if_neg]
    intro e; apply h; rw [e, length_toBits]

theorem xor_inv (M u : Bits) (h : u.length = M.length) : xorBits M (xorBits M u) = u := by
  apply List.ext_getElem
  · simp [xorBits, h]
  · intro i h1 h2
    simp [xorBits, List.getElem_zipWith]

theorem rb_xor (M : Bits) (k : ℕ) (hM : M.length = k) : (randBits k).map (xorBits M) = randBits k := by
  refine rb_ext k _ fun w => ?_
  rw [PMF.map_apply]
  simp only [rb_apply]
  by_cases hw : w.length = k
  · rw [if_pos hw, tsum_eq_single (xorBits M w)]
    · have hl : (xorBits M w).length = k := by rw [length_xorBits]; omega
      rw [if_pos hl, if_pos (xor_inv M w (by omega)).symm]
    · intro u hu
      by_cases hul : u.length = k
      · rw [if_pos hul, if_neg]
        intro e; apply hu
        rw [e, xor_inv M u (by omega)]
      · rw [if_neg hul]; simp
  · rw [if_neg hw]
    apply ENNReal.tsum_eq_zero.2
    intro u
    by_cases hul : u.length = k
    · rw [if_pos hul, if_neg]
      intro e; apply hw
      rw [e, length_xorBits]; omega
    · rw [if_neg hul]; simp

theorem uniform_map_equiv {α : Type} [Fintype α] [Nonempty α] (e : α ≃ α) :
    (PMF.uniformOfFintype α).map e = PMF.uniformOfFintype α := by
  ext b
  rw [PMF.map_apply]
  simp only [PMF.uniformOfFintype_apply]
  rw [tsum_eq_single (e.symm b)]
  · simp
  · intro a ha
    rw [if_neg]
    intro h; apply ha; rw [h]; simp

def xorEquiv (g : Block) : Block ≃ Block where
  toFun x := x ^^^ g
  invFun x := x ^^^ g
  left_inv x := by simp [BitVec.xor_assoc]
  right_inv x := by simp [BitVec.xor_assoc]

theorem T_unif (g : Block) (τ : ℕ) (hτ : τ ≤ 128) :
    randBlock.map (fun S => msb τ ((S ^^^ g).toBits)) = randBits τ := by
  have h1 : (fun S : Block => msb τ ((S ^^^ g).toBits)) = (fun S : Block => msb τ S.toBits) ∘ (xorEquiv g) := rfl
  rw [h1, ← PMF.map_comp]
  have h2 : randBlock.map (xorEquiv g) = randBlock := uniform_map_equiv _
  rw [h2]
  have h3 : (fun S : Block => msb τ S.toBits) = List.take τ ∘ Block.toBits := rfl
  rw [h3, ← PMF.map_comp, rb_block]
  have h := rb_take τ (128 - τ)
  rw [show τ + (128 - τ) = 128 by omega] at h
  exact h

end IOM.E24

namespace IOM.E24
open IOM IOM.L2

theorem blockLen_mul (x : Bits) : x.length ≤ 128 * blockLen 128 x := by
  unfold blockLen
  have h := Nat.le_ceil ((x.length : ℚ) / 128)
  have h2 : (x.length : ℚ) ≤ 128 * (⌈(x.length : ℚ) / 128⌉₊ : ℚ) := by
    have := mul_le_mul_of_nonneg_left h (by norm_num : (0:ℚ) ≤ 128)
    rwa [mul_div_cancel₀ _ (by norm_num : (128:ℚ) ≠ 0)] at this
  exact_mod_cast h2

noncomputable def ulist : ℕ → PMF (List Block)
  | 0 => PMF.pure []
  | n + 1 => randBlock.bind fun S => (ulist n).map (S :: ·)

theorem fold_acc (Is : List Block) : ∀ (F0 : List (Block × Block)) (b0 : Bool) (acc0 : List Block),
    (Is.foldlM g0Step (F0, b0, acc0)).map (fun st => st.2.2) = (ulist Is.length).map (acc0 ++ ·) := by
  induction Is with
  | nil =>
    intro F0 b0 acc0
    show (PMF.pure (F0, b0, acc0)).map _ = _
    simp [ulist, PMF.pure_map]
  | cons I tl ih =>
    intro F0 b0 acc0
    rw [List.foldlM_cons]
    show ((g0Step (F0, b0, acc0) I).bind fun st' => tl.foldlM g0Step st').map _ = _
    rw [PMF.map_bind]
    simp only [g0Step, PMF.bind_bind, PMF.pure_bind]
    simp only [ih, List.length_cons, ulist, PMF.map_bind, PMF.map_comp]
    congr 1; funext S; congr 1; funext l; simp

theorem ulist_flat (m : ℕ) : (ulist m).map (fun l => (l.map Block.toBits).flatten) = randBits (128 * m) := by
  induction m with
  | zero =>
    simp only [ulist, PMF.pure_map, mul_zero]
    symm
    refine rb_ext 0 (PMF.pure []) ?_ |>.symm
    intro u
    rw [PMF.pure_apply]
    by_cases h : u = []
    · subst h; simp [cb]
    · have : u.length ≠ 0 := fun e => h (List.length_eq_zero_iff.1 e)
      simp [h, this]
  | succ m ih =>
    rw [ulist, PMF.map_bind]
    have : ∀ S : Block, ((ulist m).map (S :: ·)).map (fun l => (l.map Block.toBits).flatten) =
        ((ulist m).map fun l => (l.map Block.toBits).flatten).map (S.toBits ++ ·) := by
      intro S; rw [PMF.map_comp, PMF.map_comp]; rfl
    simp only [this, ih]
    rw [show 128 * (m + 1) = 128 + 128 * m by ring, rb_add, ← rb_block, PMF.bind_map]
    rfl

theorem C_unif (M : Bits) (m : ℕ) (hM : M.length ≤ 128 * m) :
    (ulist m).map (fun Ss => xorBits M (msb M.length ((Ss.map Block.toBits).flatten))) = randBits M.length := by
  have f : (fun Ss : List Block => xorBits M (msb M.length ((Ss.map Block.toBits).flatten))) =
      (xorBits M) ∘ (List.take M.length) ∘ (fun l : List Block => (l.map Block.toBits).flatten) := rfl
  rw [f, ← PMF.map_comp, ← PMF.map_comp, ulist_flat]
  have h := rb_take M.length (128 * m - M.length)
  rw [show M.length + (128 * m - M.length) = 128 * m by omega] at h
  rw [h]
  exact rb_xor M _ rfl

theorem replyOf_law (τ : ℕ) (hτ : τ ≤ 128) (L : Block) (x : Bits × Bits × Bits) :
    (ulist (blockLen 128 x.2.2 + 1)).map (replyOf τ L x) = randOracle τ x := by
  have hM := blockLen_mul x.2.2
  set m := blockLen 128 x.2.2 with hm
  let C : List Block → Bits := fun Ss => xorBits x.2.2 (msb x.2.2.length ((Ss.map Block.toBits).flatten))
  have e1 : (ulist (m + 1)).map (replyOf τ L x) =
      randBlock.bind (fun S0 => (ulist m).map (fun Ss => replyOf τ L x (S0 :: Ss))) := by
    rw [ulist, PMF.map_bind]
    simp only [PMF.map_comp]; rfl
  have e2 : randBlock.bind (fun S0 => (ulist m).map (fun Ss => replyOf τ L x (S0 :: Ss))) =
      (ulist m).bind fun Ss => randBlock.map (fun S0 => replyOf τ L x (S0 :: Ss)) := by
    simp only [← PMF.bind_pure_comp]
    exact PMF.bind_comm _ _ _
  have e3 : ∀ Ss : List Block, randBlock.map (fun S0 => replyOf τ L x (S0 :: Ss)) =
      (randBits τ).map (fun t => (C Ss, t)) := by
    intro Ss
    rw [← T_unif (ghash L x.2.1 (C Ss)) τ hτ, PMF.map_comp]
    rfl
  have e4 : ((ulist m).bind fun Ss => (randBits τ).map (fun t => (C Ss, t))) =
      (randBits x.2.2.length).bind fun c => (randBits τ).map (fun t => (c, t)) := by
    rw [← C_unif x.2.2 m hM, PMF.bind_map]; rfl
  have e5 : randOracle τ x = (randBits x.2.2.length).bind fun c => (randBits τ).map (fun t => (c, t)) := by
    unfold randOracle
    rw [rb_add, PMF.map_bind]
    apply bind_congr_support
    intro u hu
    have hl := rb_len _ u hu
    rw [PMF.map_comp]
    congr 1
    funext v
    simp [Function.comp, List.take_left' hl, List.drop_left' hl]
  rw [e1, e2]
  simp only [e3]
  rw [e4, e5]

theorem orc_marg (τ : ℕ) (hτ : τ ≤ 128) (s : G0State) (x : Bits × Bits × Bits) :
    (orc g0Step τ s x).map Prod.fst = randOracle τ x := by
  rw [orc_eq, PMF.map_bind]
  simp only [PMF.pure_map]
  have : (fun st : List (Block × Block) × Bool × List Block => PMF.pure (replyOf τ s.L x st.2.2)) =
      PMF.pure ∘ (replyOf τ s.L x ∘ fun st => st.2.2) := rfl
  rw [this, PMF.bind_pure_comp, ← PMF.map_comp, fold_acc]
  have hc : (Cn s.L x).length = blockLen 128 x.2.2 + 1 := by simp [Cn]
  rw [hc, PMF.map_comp]
  have : ((fun l : List Block => [] ++ l) : List Block → List Block) = id := by funext l; simp
  rw [this, Function.comp_id]
  exact replyOf_law τ hτ s.L x

end IOM.E24

namespace IOM.E24
open IOM IOM.L2

theorem g0_marg (τ : ℕ) (hτ : τ ≤ 128) : ∀ (A : PrivAdv) (s : G0State),
    (A.runState (orc g0Step τ) s).map Prod.fst = A.run (randOracle τ) := by
  intro A
  induction A with
  | ret b =>
    intro s
    simp only [OracleAdv.runState, PMF.pure_map, run_ret]
  | sample p k ih =>
    intro s
    simp only [OracleAdv.runState, PMF.map_bind, run_sample]
    congr 1; funext i; exact ih i s
  | query x k ih =>
    intro s
    have hR : (OracleAdv.query x k).runState (orc g0Step τ) s =
        (orc g0Step τ s x).bind fun rs => (k rs.1).runState (orc g0Step τ) rs.2 := rfl
    rw [hR, PMF.map_bind, run_query]
    simp only [ih]
    rw [← orc_marg τ hτ s x, PMF.bind_map]
    rfl

theorem g0Run_marg (τ : ℕ) (hτ : τ ≤ 128) (A : PrivAdv) :
    (g0Run τ A).map Prod.fst = A.run (randOracle τ) := by
  unfold g0Run
  rw [PMF.map_bind]
  simp only [g0Oracle_eq, g0_marg τ hτ]
  exact PMF.bind_const _ _

end IOM.E24

theorem eq_24_dev (τ : ℕ) (hτ : 64 ≤ τ ∧ τ ≤ 128) (q σ ℓN : ℕ) (A : IOM.PrivAdv)
    (hA : IOM.PrivResources τ q σ ℓN A) :
    IOM.advPriv τ IOM.randFunc A ≤ IOM.prG0 τ A fun s => s.bad = true := by
  unfold IOM.advPriv
  rw [IOM.E24.A_eq, ← IOM.E24.g0Run_marg τ hτ.2 A]
  exact IOM.E24.B_bound τ A

theorem solution (τ : ℕ) (hτ : 64 ≤ τ ∧ τ ≤ 128) (q σ ℓN : ℕ) (A : IOM.PrivAdv)
    (hA : IOM.PrivResources τ q σ ℓN A) :
    IOM.advPriv τ IOM.randFunc A ≤ IOM.prG0 τ A fun s => s.bad = true :=
  eq_24_dev τ hτ q σ ℓN A hA
