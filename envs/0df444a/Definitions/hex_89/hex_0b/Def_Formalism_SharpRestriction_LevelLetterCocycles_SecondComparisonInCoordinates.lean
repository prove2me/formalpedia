-- Prove2me | Definitions.hex_89.hex_0b.Def_Formalism_SharpRestriction_LevelLetterCocycles_SecondComparisonInCoordinates
-- name    : Formalism_SharpRestriction_LevelLetterCocycles_SecondComparisonInCoordinates
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T06:19:31.893748+00:00
-- url     : https://prove2.me/theorems/890b1c0f-cfd0-4c2c-a703-673658118002
-- title:
--   Second Comparison In Coordinates
-- statement:
--   Definitions and structural lemmas for Second Comparison In Coordinates, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/SecondComparisonInCoordinates.lean

import Definitions.hex_85.hex_c7.Def_Formalism_SharpRestriction_LevelLetterCocycles_CoordHomMapTrace
import Definitions.hex_a4.hex_11.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExponentWindowSubsetShort
import Definitions.hex_4b.hex_52.Def_Formalism_SharpRestriction_LevelLetterCocycles_DeltaInvariantLattices
import Definitions.hex_e0.hex_8d.Def_Lemmata_FirstBlockLemmaI_Imports
import Definitions.hex_0b.hex_aa.Def_Lemmata_GeneralBFactRightForm_Imports
import Theorems.hex_88.hex_03.Thm_Bl_FirstBlockLemmaE_goal1
import Theorems.hex_00.hex_86.Thm_Bl_FirstBlockLemmaI_goal1
import Theorems.hex_92.hex_ac.Thm_Bl_general_b_fact_right_form_goal1
import Theorems.hex_56.hex_23.Thm_Bl_general_b_fact_right_ter_form_goal1
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_90.hex_e1.Thm_Formalism_MainNotions_WachCoordinates_Br_BaseId_d_p
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.WachCoordinates.Br
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} [NeZero n] {W : LocWach PD LL O v n}
    {I : BaseId W} {T : LocLat G Qp LL O}
abbrev RingA (W : LocWach PD LL O v n) : Prop :=
  Formalism.MainNotions.DeltaInvariantLattices.wachRingRelations W 1 (PD.p - 1) W.π₀ (fun _ => Polynomial.X + Polynomial.C ((PD.p : ℕ) : O))
theorem isUnit_π₀ (hR : RingA W) : IsUnit (algebraMap (LetA O n) W.EE W.π₀) := by
  obtain ⟨w, hw⟩ := hR.2.2.1
  rw [hw, map_mul, map_pow]
  exact (w.isUnit.map _).mul (W.EE_π.pow _)
theorem isUnit_add_of_mem_jacobson {R : Type} [CommRing R] {u z : R} (hu : IsUnit u)
    (hz : z ∈ (⊥ : Ideal R).jacobson) : IsUnit (u + z) := by
  first | exact Bl.FirstBlockLemmaI.goal1 .. | (apply Bl.FirstBlockLemmaI.goal1 <;> assumption) | (intros; apply Bl.FirstBlockLemmaI.goal1 <;> assumption) | (apply @Bl.FirstBlockLemmaI.goal1 <;> assumption) | (intros; apply @Bl.FirstBlockLemmaI.goal1 <;> assumption) | (apply @Bl.FirstBlockLemmaI.goal1 <;> first | assumption | infer_instance) | exact @Bl.FirstBlockLemmaI.goal1 R ‹_› u z hu hz | exact @Bl.FirstBlockLemmaI.goal1 R ‹_› u z hu | exact @Bl.FirstBlockLemmaI.goal1 R ‹_› u z | exact @Bl.FirstBlockLemmaI.goal1 R ‹_› u | exact @Bl.FirstBlockLemmaI.goal1 R ‹_› | exact @Bl.FirstBlockLemmaI.goal1 R
theorem isUnit_pS (hR : RingA W) (hT : ToolsAlg W) (s : ℕ) :
    IsUnit (algebraMap (LetA O n) W.EE (pS W s)) := by
  have := W.EE_complete
  obtain ⟨u, P, hu, hmon, hdeg, hdiv, he⟩ := hT.2.1 s
  rw [he, map_mul]
  refine (hu.map _).mul ?_
  rw [← Polynomial.aeval_algebraMap_apply W.EE W.π₀ P, Polynomial.aeval_eq_sum_range,
    Finset.sum_range_succ, hmon.coeff_natDegree, one_smul, add_comm]
  refine isUnit_add_of_mem_jacobson ((isUnit_π₀ hR).pow _)
    (IsAdicComplete.le_jacobson_bot (Ideal.span {((PD.p : ℕ) : W.EE)}) ?_)
  refine Ideal.sum_mem _ fun k hk => ?_
  obtain ⟨c, hc⟩ := hdiv k (by rw [← hdeg]; exact Finset.mem_range.1 hk)
  rw [hc, mul_smul, Algebra.smul_def, map_natCast]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
section Abstract
variable {O' : Type} [CommRing O'] {B' : Formalism.ExponentWindows.E.Base O'} {n' : ℕ} {V : Type} [AddCommGroup V]
  [Module (PowerSeries O') V]
def Pp (B' : Formalism.ExponentWindows.E.Base O') : Submonoid (PowerSeries O') := Submonoid.closure (Set.range B'.p)
end Abstract
theorem p_ne_zero [Nontrivial O] (hR : RingA W) (hT : ToolsAlg W) (I : BaseId W) (s : ℕ) :
    I.Bs.p s ≠ 0 := by
  intro h0
  have h1 := isUnit_pS hR hT s
  rw [← I.d_p, h0, map_zero, map_zero] at h1
  have : Nontrivial W.EE := W.EE_inj.nontrivial
  exact not_isUnit_zero h1
structure LocalWachInputs (W : LocWach PD LL O v n) (I : BaseId W) : Prop where

  s_one : W.s = 1

  p_ne_two : PD.p ≠ 2

  unram : Module.finrank K₀ K = 1

  P9 : Formalism.MainNotions.DeltaInvariantLattices.P9W W

  P5 : Formalism.MainNotions.DeltaInvariantLattices.P5W W

  P6 : Formalism.MainNotions.DeltaInvariantLattices.WachSaturationExactness W

  tools : ToolsAlg W

  p_ne_zero : ((PD.p : ℕ) : O) ≠ 0

  cardΔ : IsUnit ((W.DelF.card : ℕ) : O)

  inj : I.Inj

  full : I.Full
def boxM (Gp S η : ℕ) (ty : ZMod n → LT) (i : ZMod n) : ℕ :=
  match ty i with
  | .thin => Gp
  | .up _ => η
  | .down b => b + S
def boxH (Gp S η : ℕ) (ty : ZMod n → LT) (i : ZMod n) : ℕ :=
  Formalism.ExponentWindows.E.hJ Gp S η (kdOf ty i) (bbOf ty i)
def UnitGen (W : LocWach PD LL O v n) (e : W.DD W.one) : Prop :=
  W.N W.one = Submodule.span (LetA O n) {e} ∧ W.φD W.one e = e ∧ (∀ g, W.γD W.one g e = e) ∧
    ∀ a : LetA O n, a • e = 0 → a = 0
end Formalism.MainNotions.WachCoordinates.Br


