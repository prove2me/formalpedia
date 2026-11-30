-- Prove2me | Definitions.hex_b6.hex_e6.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_FlagLine
-- name    : GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_FlagLine
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T07:59:09.114124+00:00
-- url     : https://prove2.me/theorems/b6e6067b-f6e1-4839-9562-c2a9a6e3e6d2
-- title:
--   Flag Line
-- statement:
--   Definitions and structural lemmas for Flag Line, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/FrameDefinitions/FlagLine.lean

import Mathlib
import Definitions.hex_17.hex_29.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_HasCoverByOne
import Theorems.hex_6e.hex_d5.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_hasCoverBy_one_50abedecca77
import Theorems.hex_00.hex_b7.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_isUnitOn_one_762773d2e406

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.Heights₂.Heights.LowerBoundFree.Line
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
def colRestrict {s : ℕ} (A : Fin s → Fin 2) : (Fin 2 → Ω) →ₗ[Ω] (Fin s → Ω) where
  toFun w a := w (A a)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
def coordFun (s : ℕ) (m : Fin 2) : Module.Dual Ω (⋀[Ω]^s (Fin 2 → Ω)) :=
  exteriorPower.alternatingMapLinearEquiv
    ((Matrix.detRowAlternating (n := Fin s) (R := Ω)).compLinearMap (colRestrict fun _ => m))
theorem coordFun_one (m : Fin 2) (v : Fin 1 → Fin 2 → Ω) :
    coordFun 1 m (exteriorPower.ιMulti Ω 1 v) = v 0 m := by
  simp only [coordFun, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
    AlternatingMap.compLinearMap_apply]
  change Matrix.det (Matrix.of fun i => (colRestrict fun _ => m) (v i)) = _
  rw [Matrix.det_unique]
  rfl
def pick (A : Fin 1 → Fin 2) (m : Fin 2) : Ω := if m = A 0 then 1 else 0
theorem pick_mem (c : Unit → Fin 2) (A : Fin 1 → Fin 2) (m : Fin 2) :
    (1 : Ω) ^ 0 * pick A m ∈ chartRing ℤ (segreCoord yLine) c := by
  unfold pick
  split_ifs
  · simp
  · simp
theorem pick_sum (c : Unit → Fin 2) (A A' : Fin 1 → Fin 2) :
    ∑ m : Fin 2, pick A m * (coordFun 1 m (exteriorPower.ιMulti Ω 1 (⇑(Pi.basisFun Ω (Fin 2)) ∘ A')) *
      chartMono yLine c (-0)) = if A' = A then 1 else 0 := by
  simp only [coordFun_one, chartMono, neg_zero, Pi.zero_apply, zpow_zero, Finset.prod_const_one, mul_one,
    Function.comp_apply, Pi.basisFun_apply, pick]
  have hAA : A' = A ↔ A' 0 = A 0 := ⟨fun h => h ▸ rfl, fun h => funext fun a => by
    rw [Fin.fin_one_eq_zero a]; exact h⟩
  by_cases h : A' 0 = A 0
  · rw [if_pos (hAA.2 h), h]
    simp [Pi.single_apply]
  · rw [if_neg (fun h' => h (hAA.1 h'))]
    simpa [Pi.single_apply] using h
def linePl (II : IntersectionSystem)
    (hII : ∀ W : Ideal (MRing (PBlk 2)), IsArithVar W 1 → 0 ≤ II Unit (PBlk 2) W 1 ![fsLine 2]) :
    PlueckerData (lineData II hII) where
  e _ := ⇑(Pi.basisFun Ω (Fin 2))
  e_indep _ := (Pi.basisFun Ω (Fin 2)).linearIndependent
  e_span _ := (Pi.basisFun Ω (Fin 2)).span_eq
  M _ _ := 2
  M_ge _ i := by
    obtain ⟨i, hi⟩ := i
    obtain rfl : i = 0 := by change i < 1 at hi; omega
    show Nat.choose 2 1 ≤ 2
    decide
  bdeg _ _ := 0
  gen _ i m := coordFun _ m
  global _ i m c _ v hv := by
    obtain ⟨i, hi⟩ := i
    obtain rfl : i = 0 := by change i < 1 at hi; omega
    show coordFun 1 m (exteriorPower.ιMulti Ω 1 v) * chartMono yLine c (-0) ∈
      chartRing ℤ (segreCoord yLine) c
    rw [coordFun_one]
    simp only [chartMono, neg_zero, Pi.zero_apply, zpow_zero, Finset.prod_const_one, mul_one]
    exact mem_trivLat.1 (hv 0) m
  generates _ i c _ := by
    obtain ⟨i, hi⟩ := i
    obtain rfl : i = 0 := by change i < 1 at hi; omega
    refine hasCoverBy_one _ _ ⟨⇑(Pi.basisFun Ω (Fin 2)), isFrameOver_line (c ()),
      (Pi.basisFun Ω (Fin 2)).span_eq, fun A _ => ⟨pick A, fun m => ⟨0, pick_mem c A m⟩,
        fun A' _ => pick_sum c A A'⟩⟩
  wdeg _ := 0
  ω _ := exteriorPower.ιMulti Ω 2 ⇑(Pi.basisFun Ω (Fin 2))
  detW _ c _ := hasCoverBy_one _ _ ⟨⇑(Pi.basisFun Ω (Fin 2)), isFrameOver_line (c ()),
    (Pi.basisFun Ω (Fin 2)).span_eq, 1, isUnitOn_one _ _ _, by simp [chartMono]; rfl⟩
section PY
variable (II : IntersectionSystem)
  (hII : ∀ W : Ideal (MRing (PBlk 2)), IsArithVar W 1 → 0 ≤ II Unit (PBlk 2) W 1 ![fsLine 2])
abbrev SY : Type := Σ k, (linePl II hII).ιY k
def splitY : SY II hII → Fin 2 ⊕ Fin 2
  | ⟨Sum.inl _, t⟩ => Sum.inr t
  | ⟨Sum.inr _, m⟩ => Sum.inl m
def rhoY : MRing (linePl II hII).ιY →+* MvPolynomial (Fin 2) L :=
  (MvPolynomial.map ((algebraMap (MvPolynomial (Fin 2) ℚ) L).comp (MvPolynomial.map (Int.castRingHom ℚ)))).comp
    ((MvPolynomial.sumAlgEquiv ℤ (Fin 2) (Fin 2)).toRingHom.comp (rename (splitY II hII)).toRingHom)
abbrev GIdx : Type := Unit × Fin (lineData II hII).N × Fin (lineData II hII).N
def coneY : MRing (linePl II hII).ιY →+* MvPolynomial (Unit ⊕ (Unit × Fin ((lineData II hII).N - 1)))
    (MvPolynomial (GIdx II hII) Ω) :=
  MvPolynomial.eval₂Hom (algebraMap ℤ _) fun p =>
    match p with
    | ⟨Sum.inl k, t⟩ => C (C (yLine ⟨(), t⟩)) * X (Sum.inl k)
    | ⟨Sum.inr q, m⟩ =>
      C (X ((), (⟨0, by show 0 < 2; decide⟩ : Fin (lineData II hII).N), m) : MvPolynomial (GIdx II hII) Ω) *
        X (Sum.inr q)
def thetaC : MvPolynomial (GIdx II hII) Ω →+* MvPolynomial (Fin 2) L :=
  MvPolynomial.eval₂Hom ((C : L →+* MvPolynomial (Fin 2) L).comp (algebraMap Ω L))
    fun p : GIdx II hII => if (p.2.1 : ℕ) = 0 then X (show Fin 2 from p.2.2) else 0
def thetaY : MvPolynomial (Unit ⊕ (Unit × Fin ((lineData II hII).N - 1))) (MvPolynomial (GIdx II hII) Ω) →+*
    MvPolynomial (Fin 2) L :=
  MvPolynomial.eval₂Hom (thetaC II hII) fun k =>
    match k with
    | Sum.inl _ => C (xL 0)
    | Sum.inr _ => 1
end PY
end GroundTheory.Heights₂.Heights.LowerBoundFree.Line


