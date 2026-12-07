-- Prove2me | Definitions.hex_59.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSetupPinnedCh
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSetupPinnedCh
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T19:50:41.058411+00:00
-- url     : https://prove2.me/theorems/59d1e2b6-6eb7-5c3d-bc05-80e0213dd22f
-- title:
--   Exists Setup Pinned Ch
-- statement:
--   Definitions and structural lemmas for Exists Setup Pinned Ch, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsSetupPinnedCh.lean

import Mathlib
import Definitions.hex_85.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GoodSetupCountEqZeroOffBadPlaces
import Definitions.hex_a9.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSetup
import Definitions.hex_38.hex_00.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnivChar
import Definitions.hex_86.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NoFormsOff
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_bb.hex_19.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__WeilRepresentationUnitaryPair_ea616377c41c0a47
import Definitions.hex_00.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SetHypOfIsTripleOfGalHodge
import Theorems.hex_26.hex_4f.Thm_GlobalTheory_SeriesTie_Complex_levOf_chi
import Theorems.hex_5d.hex_60.Thm_GlobalTheory_SeriesTie_Complex_levOf_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum
  IsDedekindDomain NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.ExportSeries GlobalTheory.SeriesTie
open Formalism.IndefR.Links
open Neutral.B1 (Ideles)
open GlobalTheory.HeckeGal (Gab toAb IsGlobalArtin)
open Formalism.L2.Host (embLL0)
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.SeriesTie.ComplexCh
variable {D : D7}
variable {Γ : Type} [Group Γ] [Fintype Γ] {Pl0 I0 T : Type}
  {A3 : FamIn3 D.what₂.LL Γ Pl0 I0 (List ℕ) T D.R.m} {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
open GlobalTheory.SeriesTie.Complex (eGc levOf castG levOf_mem levOf_chi)
end GlobalTheory.SeriesTie.ComplexCh
end
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2 Formalism.L2.Host Formalism.L2.DIV Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links
  Formalism.IndefR.NX GlobalTheory.HeightCounting GlobalTheory.TwInputs GlobalTheory.SeriesTie NumberField IsDedekindDomain Polynomial
open Formalism.MainNotions.IntegralHeckeForms (TwOK ClsQ HkIdx V0 Fm0)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
namespace GlobalTheory.TwInputs.SetupPinCh
end GlobalTheory.TwInputs.SetupPinCh
end


