-- Prove2me | Definitions.hex_a1.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SemistableExpCocycleCoboundaryModFil
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SemistableExpCocycleCoboundaryModFil
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T10:15:14.056981+00:00
-- url     : https://prove2.me/theorems/a1f2866a-ccb6-5b9f-8bed-d9194a0877e9
-- title:
--   Semistable Exp Cocycle Coboundary Mod Fil
-- statement:
--   Definitions and structural lemmas for Semistable Exp Cocycle Coboundary Mod Fil, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SemistableExpCocycleCoboundaryModFil.lean

import Mathlib
import Definitions.hex_5f.hex_84.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TrivIsCr
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_71.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EcoefQNormLe
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
import Definitions.hex_4e.hex_4f.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisMaps
import Definitions.hex_65.hex_fa.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisMapsLoc
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP GlobalTheory.MemLoc GlobalTheory.Pst GlobalTheory.BKLim GlobalTheory.Cong Matrix
open scoped Formalism.Per NNReal
noncomputable section
namespace GlobalTheory.SstPer.Cob
def texp {S : Type} [CommRing S] (ψ : ℚ →+* S) {d : ℕ} (N : Matrix (Fin d) (Fin d) S) (x : S) :
    Matrix (Fin d) (Fin d) S :=
  ∑ n ∈ Finset.range d, (ψ ((n.factorial : ℚ)⁻¹) * x ^ n) • N ^ n
end GlobalTheory.SstPer.Cob
namespace GlobalTheory.SstPer.Cob
variable {l : ℕ} [Fact l.Prime]
def qD (C : Core l) : ℚ →+* Per.BdRp l :=
  (C.o.comp (algebraMap ℚ_[l] (Om l))).comp (algebraMap ℚ ℚ_[l])
end GlobalTheory.SstPer.Cob
namespace GlobalTheory.SstPer.Cob
variable {l : ℕ} [Fact l.Prime]
end GlobalTheory.SstPer.Cob
namespace GlobalTheory.SstPer.Cob
end GlobalTheory.SstPer.Cob


