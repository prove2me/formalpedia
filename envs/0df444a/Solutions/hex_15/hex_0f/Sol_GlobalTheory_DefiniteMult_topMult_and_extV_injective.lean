-- Prove2me | solution 1 for GlobalTheory.DefiniteMult.topMult_and_extV_injective
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T20:40:42.385903+00:00
-- url     : https://prove2.me/submissions/dfd63498-11bd-437c-a2fd-3a27b96069cf

import Mathlib
import Definitions.hex_93.hex_c7.Def_Formalism_LocalToGlobal_IndefiniteReal_IsMultMapUnivZero
import Definitions.hex_0a.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsDefiniteOfAllPlus
import Definitions.hex_a7.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TopMultAndExtVInjective
import Theorems.hex_44.hex_df.Thm_GlobalTheory_DefiniteMult_extV_injective
import Theorems.hex_76.hex_91.Thm_GlobalTheory_DefiniteMult_range_top
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.DefiniteMult
theorem solution : ∀ (D : D7) (G : Type) [Group G] [Fintype G] (Pl0 T : Type) (A : FamIn D.what₂.LL G Pl0 T D.R.m) (Ks : Type) [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks) (F : Face D A), R.BaseW F → Formalism.IndefR.RecTie.TopMultH R ∧ ∀ i t, Function.Injective (R.extV i t) := by
  intro D G _ _ Pl0 T A Ks _ _ _ R F h
  refine ⟨?_, fun i t => extV_injective R h.models.HV i t⟩
  intro t
  exact range_top R h.models.inf h.models.cX h.models.prX h.models.HX t
