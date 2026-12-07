-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SphTheta.char_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:58:14.032403+00:00
-- url     : https://prove2.me/submissions/88228a4e-0e02-4644-926d-2781d9080688

import Definitions.hex_df.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntInd
import Definitions.hex_63.hex_83.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SphericalSplitOfPointwise
import Theorems.hex_5a.hex_a1.Thm_GlobalTheory_CompanionTheory_SphTheta_mem_units_iff_modulus

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 GlobalTheory.CompanionTheory.SphTheta
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open scoped ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SphTheta
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
namespace GlobalTheory.CompanionTheory.SphTheta
theorem _root_.solution {c : Fˣ →* ℂˣ} (hc : IsUnramifiedChar c) {u : Fˣ}
    (hu : modulus (u : F) = 1) : ((c u : ℂˣ) : ℂ) = 1 := by
  have : c u = 1 := hc (mem_units_iff_modulus.2 hu)
  rw [this, Units.val_one]
end GlobalTheory.CompanionTheory.SphTheta
