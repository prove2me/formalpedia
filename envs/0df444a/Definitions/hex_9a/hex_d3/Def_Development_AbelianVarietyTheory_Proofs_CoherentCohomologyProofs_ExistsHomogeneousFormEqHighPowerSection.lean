-- Prove2me | Definitions.hex_9a.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsHomogeneousFormEqHighPowerSection
-- name    : Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsHomogeneousFormEqHighPowerSection
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T10:03:17.109855+00:00
-- url     : https://prove2.me/theorems/9ad34d2c-1989-5d37-81e3-7cd7dc8c15c7
-- title:
--   Exists Homogeneous Form Eq High Power Section
-- statement:
--   Definitions and structural lemmas for Exists Homogeneous Form Eq High Power Section, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/ExistsHomogeneousFormEqHighPowerSection.lean

import Mathlib
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_57.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_ExistsAwayFracOfMemHomLoc
import Definitions.hex_df.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_CubeTotalComplexAcyclicOfSlicesInductionOnCard
import Definitions.hex_96.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsDehomogenisationTwistedChartStatement
import Definitions.hex_85.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsXPowSmulEqZeroOfEqXSubOneSmul
import Definitions.hex_e3.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsSmulOfTwCoord
import Definitions.hex_61.hex_52.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MemSpanOfSaturatingOfLe
import Theorems.hex_a7.hex_5e.Thm_GlobalTheory_AbLaw_SecOnR_compat
import Theorems.hex_73.hex_0b.Thm_GlobalTheory_AbLaw_SecOn_mulSec_comm
import Theorems.hex_b2.hex_e9.Thm_ReciprocityTheory_ChartRestriction_G_DVR_rs_rs
import Theorems.hex_fe.hex_32.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_compat
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry DirectSum TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AbLaw
noncomputable section
namespace GlobalTheory
namespace AbLaw
variable {R : Type} [CommRing R] {Y : Scheme.{0}} (f : Y ⟶ Spec (CommRingCat.of R)) {H : LB Y}
  {m : ℕ} (s : Fin (m + 1) → LB.Sec H) (M : LB Y)
theorem operatorsCommute_mulSec (V : Y.Opens) :
    OperatorsCommute (ι := Fin (m + 1)) (A := fun t => SecOnR f (tw M H t) V)
      fun i t => SecOnR.mulSec f M t (s i) V :=
  fun i j _ a => SecOn.mulSec_comm (s i) (s j) a
def twZeroTrivEquiv (hH : H.IsLB) (V : Y.Opens) :
    Γ(Y, V) ≃ₗ[Γ(Y, V)] SecOn (tw (Inh.trivLB Y) H 0) V :=
  (secOnTrivEquiv V).symm ≪≫ₗ SecOn.twZeroEquiv (Inh.trivLB_isLB Y) hH V
def twTrivOfSec {t : ℤ} (σ : LB.Sec (pw H t)) : SecOn (tw (Inh.trivLB Y) H t) ⊤ :=
  SecOn.twMk t (fun _ k => rs Y (inf_le_right.trans inf_le_right) (σ.f k))
    fun p q k l O hp hq hM hH => by
      have e := (congrArg (rs Y hH) (σ.compat k l)).trans (map_mul (rs Y hH) _ _)
      have e₁ : res hM ((Inh.trivLB Y).g p q) = 1 := map_one _
      rw [e₁, _root_.one_mul, ← map_zpow]
      exact ((rs_rs _ _ _).trans (rs_rs _ _ _).symm).trans
        (e.trans (congrArg₂ (· * ·) rfl ((rs_rs _ _ _).trans (rs_rs _ _ _).symm)))
end AbLaw
end GlobalTheory


