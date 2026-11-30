-- Prove2me | Definitions.hex_b0.hex_c8.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsPushDown
-- name    : GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsPushDown
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T08:11:38.999935+00:00
-- url     : https://prove2.me/theorems/b0c81c46-5c7e-50ac-97a6-99200af1cd4e
-- title:
--   Statements Push Down
-- statement:
--   Definitions and structural lemmas for Statements Push Down, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/StatementsPushDown.lean

import Mathlib
import Definitions.hex_ec.hex_a7.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsHodgeFlag
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_ed.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedF
import Definitions.hex_b9.hex_af.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_Statements
import Definitions.hex_e6.hex_5d.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsPFStep
import Definitions.hex_ce.hex_ee.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PPFHoriz
import Theorems.hex_0c.hex_87.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_Line_PY_line_5472eafa9f30
import Theorems.hex_67.hex_60.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_PlueckerData_imageZ_forget_flagPrime_60e3c92a72f7
import Theorems.hex_81.hex_87.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_PlueckerData_imageZ_xV_PY_071e2230524f
import Theorems.hex_4d.hex_17.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_PlueckerData_isBlockMap_xV_ec1061a06ffa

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
namespace GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4
def PushDown.Statement : Prop :=
  ∀ (II : IntersectionSystem), IsFullIntersectionSystem II →
  ∀ (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)]
    (Ω : Type) [Field Ω] [Algebra ℚ Ω] (E : Ψ → Type) [∀ τ, AddCommGroup (E τ)] [∀ τ, Module Ω (E τ)]
    (D : ComponentData II Ψ K ι Ω E) (Pl : PlueckerData D) (H : HodgeData D) (B : AdaptedBasis H),
    (∀ (G : GenFibre Pl.xV (Pl.flagPrime B))
        (J : IFamily G.Φ (fibreIdx Pl.ιY (Sum.inl : K → K ⊕ (Ψ × Fin (D.N - 1)))))
        (L : Fin (D.n + 1) → HermLine ι) (L' : Fin (D.n + 1) → HermLine Pl.ιY)
        (N : Fin D.flagDim0 → HermLine Pl.ιY),
        IsFieldIntersection J → (∀ j, IsSmoothHerm (L j)) → (∀ j, IsPullHerm Sum.inl Pl.xV (L j) (L' j)) →
        (∀ j, IsSmoothHerm (N j)) →
        II _ Pl.ιY (Pl.flagPrime B) (D.n + 1 + D.flagDim0) (Fin.append L' N) =
          (J (fibreIdeal Sum.inl G) D.flagDim0 (fun j => fibreDeg Sum.inl (N j).a) : ℝ) *
            II K ι (mCoordIdeal D.y) (D.n + 1) L) ∧
    (∀ (d r : ℕ) (L : Fin d → HermLine ι) (L' : Fin d → HermLine Pl.ιY) (N : Fin r → HermLine Pl.ιY),
        d + r = D.n + 1 + D.flagDim0 → D.n + 1 < d → (∀ j, IsSmoothHerm (L j)) →
        (∀ j, IsPullHerm Sum.inl Pl.xV (L j) (L' j)) → (∀ j, IsSmoothHerm (N j)) →
        II _ Pl.ιY (Pl.flagPrime B) (d + r) (Fin.append L' N) = 0)
section Bot
variable {K : Type} {ι : K → Type} {K' : Type} {ι' : K' → Type}
abbrev botAlgBase (v : (Σ k, ι k) → (Σ k', ι' k')) : Algebra (MRing ι) (FractionRing (MRing ι')) :=
  ((algebraMap (MRing ι') (FractionRing (MRing ι'))).comp (rename v : MRing ι →ₐ[ℤ] MRing ι').toRingHom).toAlgebra
theorem botAlgBase_injective {v : (Σ k, ι k) → (Σ k', ι' k')} (hv : Function.Injective v) :
    Function.Injective (@algebraMap (MRing ι) (FractionRing (MRing ι')) _ _ (botAlgBase v)) :=
  (IsFractionRing.injective (MRing ι') (FractionRing (MRing ι'))).comp (rename_injective _ hv)
abbrev botAlg (v : (Σ k, ι k) → (Σ k', ι' k')) (hv : Function.Injective v) :
    Algebra (FractionRing (MRing ι)) (FractionRing (MRing ι')) :=
  letI := botAlgBase v
  haveI : FaithfulSMul (MRing ι) (FractionRing (MRing ι')) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (botAlgBase_injective hv)
  FractionRing.liftAlgebra _ _
theorem botAlg_algebraMap {v : (Σ k, ι k) → (Σ k', ι' k')} (hv : Function.Injective v) (f : MRing ι) :
    @algebraMap _ _ _ _ (botAlg v hv) (algebraMap (MRing ι) (FractionRing (MRing ι)) f) =
      algebraMap (MRing ι') (FractionRing (MRing ι')) (rename v f) := by
  let := botAlgBase v
  have : FaithfulSMul (MRing ι) (FractionRing (MRing ι')) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (botAlgBase_injective hv)
  exact IsFractionRing.lift_algebraMap (botAlgBase_injective hv) f
def genFibreBot (v : (Σ k, ι k) → (Σ k', ι' k')) (hv : Function.Injective v) :
    GenFibre v (⊥ : Ideal (MRing ι')) where
  Φ := FractionRing (MRing ι)
  Φ' := FractionRing (MRing ι')
  alg := botAlg v hv
  x p := algebraMap (MRing ι) (FractionRing (MRing ι)) (X p)
  x' q := algebraMap (MRing ι') (FractionRing (MRing ι')) (X q)
  ker_x := by
    rw [show imageZ v (⊥ : Ideal (MRing ι')) = ⊥ from Ideal.comap_bot_of_injective _ (rename_injective _ hv)]
    ext f
    rw [RingHom.mem_ker, Ideal.mem_bot]
    convert map_eq_zero_iff (algebraMap (MRing ι) (FractionRing (MRing ι)))
      (IsFractionRing.injective _ _) using 2
    exact Inter.aeval_algebraMap_X_eq f
  gen c := by
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := MRing ι) c
    refine ⟨a, b, ?_, ?_⟩
    · convert IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
        (K := FractionRing (MRing ι)) hb using 2
      exact Inter.aeval_algebraMap_X_eq b
    · exact (congrArg₂ (· / ·) (Inter.aeval_algebraMap_X_eq a) (Inter.aeval_algebraMap_X_eq b)).symm
  genericFibre_ker_target := by
    ext f
    rw [RingHom.mem_ker, Ideal.mem_bot]
    convert map_eq_zero_iff (algebraMap (MRing ι') (FractionRing (MRing ι')))
      (IsFractionRing.injective _ _) using 2
    exact Inter.aeval_algebraMap_X_eq f
  compat p := by
    rw [botAlg_algebraMap, rename_X]
end Bot
def Line.projLineFlagGenericFibre :
    GenFibre (Line.linePl Line.zeroSystem fun _ _ => le_rfl).xV
      ((Line.linePl Line.zeroSystem fun _ _ => le_rfl).flagPrime (Line.lineAdapted Line.zeroSystem fun _ _ => le_rfl)) :=
  Inter.PFHoriz.genFibreOf
    (genFibreBot (Line.linePl Line.zeroSystem fun _ _ => le_rfl).xV
      (Line.linePl Line.zeroSystem fun _ _ => le_rfl).isBlockMap_xV.2.1) _
    (by
      have h1 := (Line.linePl Line.zeroSystem fun _ _ => le_rfl).imageZ_xV_PY
      have h2 : (Line.linePl Line.zeroSystem fun _ _ => le_rfl).PY = ⊥ := Line.PY_line _ _
      rw [h2] at h1
      rw [PlueckerData.imageZ_forget_flagPrime, h1])
end GroundTheory.Heights₂.Heights.LowerBoundFree


