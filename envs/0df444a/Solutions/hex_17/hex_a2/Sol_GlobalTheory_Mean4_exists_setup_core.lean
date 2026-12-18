-- Prove2me | solution 1 for GlobalTheory.Mean4.exists_setup_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-18T01:05:03.559472+00:00
-- url     : https://prove2.me/submissions/abbb3dfe-4fd7-450a-ad08-1154d0e2f2b4

import Mathlib
import Definitions.hex_8e.hex_7d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ReferenceMetricMulDualEqOne
import Definitions.hex_31.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyPolarizationDataStatement
import Definitions.hex_31.hex_99.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsBoundaryOfTorusDataStatement
import Definitions.hex_79.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlagNonempty
import Definitions.hex_ab.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyToroidalBoundaryDataOfSnc
import Definitions.hex_6e.hex_98.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_EmbeddingCompatHeq
import Definitions.hex_5f.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSetupCore
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_fe.hex_d7.Thm_GlobalTheory_Mean4O_Setup_coreWith_ofKit
import Theorems.hex_3d.hex_57.Thm_GlobalTheory_Mean4O_Setup_coreWith_withCore
import Theorems.hex_fd.hex_b3.Thm_GlobalTheory_ShFam_KitEx_key_nonempty
import Theorems.hex_3b.hex_91.Thm_GlobalTheory_ShFam_nonempty_toroidal_boundary_data
import Theorems.hex_81.hex_2d.Thm_GlobalTheory_T_exists_boundary_of_torus_data
import Theorems.hex_02.hex_88.Thm_GlobalTheory_T_nonempty_polarization_data
import Theorems.hex_ec.hex_60.Thm_GlobalTheory_UT_CoefVal_HV_le
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain TopologicalSpace
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.R.FinalTheorems
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4 GlobalTheory.Mean4O
namespace GlobalTheory.Mean4
theorem _root_.solution : ∀ D : D7, (∀ (O : Setup D) (x : ToroidalCompactificationData O.s), ∃ P h, (O.withCore x P h).CoreWith x P) ∧ ∀ (A : Amb D) (N j : ℕ) (h : 1 ≤ j ∧ j < N) (S : Sig A N j) (κ : Lv A) (s : FinalTheorems S κ) (L : CmList A) (Φ : s.Flag) (jC : ∀ (p : ℕ) [Fact p.Prime], PlL D p → (DV.KW p →+* ℂ)), ∃ (ng : NgPkg) (k : Kit s L (cxSt D.what₂.LL) jC ng) (adm : AdmSt D N j jC) (met : MetIn k.Φ), k.Φ = Φ ∧ (Setup.ofKit h k adm met).Core := by
  intro D
  refine ⟨fun O x => ?_, fun A N j h S κ s L Φ jC => ?_⟩
  · obtain ⟨P⟩ := GlobalTheory.T.nonempty_polarization_data D _ _ _ _ _ O.s O.Φ (metsOf x O.Φ) (refMet x O.Φ)
    exact ⟨P, GlobalTheory.T.exists_boundary_of_torus_data D _ _ _ _ _ O.s O.L x, O.coreWith_withCore x P _⟩
  · obtain ⟨x⟩ : Nonempty (ToroidalCompactificationData s) := nonempty_toroidal_boundary_data _ _ _ _ _ _ _ _ s.T.Z s.T.snc
    obtain ⟨P⟩ := GlobalTheory.T.nonempty_polarization_data D _ _ _ _ _ s Φ (metsOf x Φ) (refMet x Φ)
    obtain ⟨B, hB⟩ := GlobalTheory.T.exists_boundary_of_torus_data D _ _ _ _ _ s L x
    let pad := AsmCheck.padAny N j h.2.le s.Comp jC
    let k := KitEx.kitOf s L (cxSt D.what₂.LL) Φ (KitEx.key_nonempty s).some pad
    exact ⟨_, { k with B := B, fl := flBetti s Φ L, Mb := mbarOf P }, .ofPkg pad, metTrue x Φ P, rfl, x, P,
      Setup.coreWith_ofKit h _ _ hB rfl rfl⟩
end GlobalTheory.Mean4
