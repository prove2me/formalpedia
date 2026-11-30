-- Prove2me | solution 1 for PI.LocMassTypW.local_mass_type_of_parts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T14:50:04.224746+00:00
-- url     : https://prove2.me/submissions/c147f73d-55ed-44c7-b5b6-bf550050ba12

import Definitions.hex_2b.hex_d9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_OrbitMeasure
import Definitions.hex_a1.hex_dc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_HermitianFormStandardFrameVanishes
import Definitions.hex_57.hex_9d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_IndexFormulaOfSplit
import Definitions.hex_e9.hex_5a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_MemSecondProjectionIff
import Definitions.hex_23.hex_6b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_LocalLatticeOfGlobal
import Definitions.hex_1c.hex_9d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_SplitB
import Definitions.hex_5f.hex_ca.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_SaturatedSplitLattice
import Definitions.hex_f6.hex_98.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassOrder_MeasurableConjugateCompact
import Definitions.hex_cb.hex_98.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassOrder_NonDeg
import Definitions.hex_7a.hex_d2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassOrder_SelfDualMeasureSFinite
import Definitions.hex_e1.hex_83.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_LocalMassTypeOfParts
import Theorems.hex_b6.hex_9a.Thm_PI_LocMassTypW_stepCT_of
import Theorems.hex_6d.hex_c7.Thm_PI_LocMassTypW_local_mass_type_formula
import Theorems.hex_23.hex_3f.Thm_LocMassOrdSF_orbit_measure_sFinite
import Theorems.hex_b5.hex_fb.Thm_PI_LocMassTypL_index_formula_of_split
import Theorems.hex_16.hex_43.Thm_PI_LocMassTypL_latStd_of
import Theorems.hex_72.hex_0f.Thm_PI_LocMassTypL_local_lattice_of_global
import Theorems.hex_57.hex_a2.Thm_PI_LocMassTypM_orbit_measure
import Theorems.hex_21.hex_37.Thm_PI_LocMassTypS_split_reduction
import Theorems.hex_a5.hex_93.Thm_PI_LocMassTypW_saturated_split_lattice
import Theorems.hex_db.hex_3b.Thm_PI_LocMassTypW_stepOm_ofK
import Theorems.hex_2a.hex_b3.Thm_PI_LocMassTypW_stepW_of
import Theorems.hex_df.hex_86.Thm_PI_LocMassTypW_transitiveOverLocalRings


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.LocMassTypW
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.LocVol MeasureTheory NumberField
  IsDedekindDomain
open scoped TensorProduct
namespace PI.LocMassTypW
theorem _root_.solution (hRK : RightK) (hKU : KUnip1)
    {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (ψ : AddChar (AF F) ℂ) (v : HeightOneSpectrum (𝓞 F))
    {r : ℕ} (g : ℕ) (P P' : Frame E n r) (Λ : Set (Fin n → E)) :
    Formalism.L2.SG.LocVol.TypLocAt σ J ψ v g P P' Λ :=
  local_mass_type_formula
    (stepOm_ofK (stepW_of PI.LocMassTypS.split_reduction (PI.LocMassTypL.latStd_of PI.LocMassTypS.split_reduction)
      saturated_split_lattice transitiveOverLocalRings) PI.LocMassTypM.orbit_measure hRK LocMassOrdSF.orbit_measure_sFinite)
    (stepCT_of hKU) (PI.LocMassTypL.index_formula_of_split PI.LocMassTypS.split_reduction hKU)
    PI.LocMassTypL.local_lattice_of_global σ J ψ v g P P' Λ
end PI.LocMassTypW
