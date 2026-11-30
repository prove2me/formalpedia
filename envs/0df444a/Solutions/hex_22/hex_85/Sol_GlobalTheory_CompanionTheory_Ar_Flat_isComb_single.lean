-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.isComb_single
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:03:29.2285+00:00
-- url     : https://prove2.me/submissions/c7408cb4-4c40-4730-9b20-44daa0a4327f

import Mathlib
import Definitions.hex_11.hex_21.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsConstMul
import Definitions.hex_fe.hex_12.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FixedByAutomorphismsMemFieldStatement
import Definitions.hex_29.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FramedPointDescendsStatement
import Definitions.hex_9d.hex_62.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlatGenFrameIndependentStatement
import Definitions.hex_09.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlatGenFrameComplexCompat
import Theorems.hex_89.hex_bd.Thm_GlobalTheory_CompanionTheory_Ar_Flat_epsMul_zero_eq
import Theorems.hex_1a.hex_64.Thm_GlobalTheory_CompanionTheory_Ar_Flat_epsMul_one_eq
import Theorems.hex_df.hex_09.Thm_GlobalTheory_CompanionTheory_Ar_Flat_comp_one_over
import Theorems.hex_16.hex_65.Thm_GlobalTheory_CompanionTheory_Ar_Flat_prod_ofFn_single
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
variable {S : Scheme.{0}} {R : Type} [CommRing R]
namespace GlobalTheory.CompanionTheory.Ar.Flat
theorem _root_.solution {G : Over S} [GrpObj G] {x : Sp R ⟶ S} {n : ℕ} (w : Fin n → (epsAt x ⟶ G))
    (hw : ∀ i, GlobalTheory.CompanionTheory.Ar.IsTanAt G x (w i)) (j : Fin n) : GlobalTheory.CompanionTheory.Ar.Fl.IsComb (Pi.single j 1) w (w j) := by
  classical
  refine ⟨fun i => if i = j then w i else 1, fun i => ?_, ?_⟩
  · show Over.Hom.left (if i = j then w i else 1) = _
    by_cases hij : i = j
    · subst hij
      simp [epsMul_one_eq, spMap]
    · rw [if_neg hij, Pi.single_eq_of_ne hij, epsMul_zero_eq]
      have h1 := comp_one_over (M := G)
        (Over.homMk (Spec.map (CommRingCat.ofHom (algebraMap R (DualNumber R)))) rfl :
          GlobalTheory.CompanionTheory.Ar.epsAt x ⟶ Over.mk x)
      rw [← h1, Over.comp_left, ← hw i]
      simp [spMap]
  · rw [prod_ofFn_single _ j fun i hi => if_neg hi, if_pos rfl]
end GlobalTheory.CompanionTheory.Ar.Flat
