-- Prove2me | solution 1 for UpperTheory.Gal.CertificateRingHomMap.Cert.map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T13:02:55.983161+00:00
-- url     : https://prove2.me/submissions/ed12f314-5134-4ef9-99bb-7d5148271c05

import Mathlib
import Definitions.hex_69.hex_1a.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_TraceDefinitePairsEqAutomorphicTrace
import Definitions.hex_36.hex_55.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ProjectiveAutomorphicHecke_MapWopWmap
import Theorems.hex_29.hex_ff.Thm_UpperTheory_Gal_CertificateRingHomMap_map_wop_wmap
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.Gal UpperTheory.Gal.CertificateRingHomMap
open Module
universe u v
namespace UpperTheory.Gal.CertificateRingHomMap
namespace Cert
theorem _root_.solution {F K A B J : Type*} [Field F] [Field K] [Ring A] [Ring B] [Algebra F A] [Algebra K B] (f : F →+* K) (g : A →+* B)
    (hg : ∀ c, g (algebraMap F A c) = algebraMap K B (f c)) {T : J → A} {θ : J → F} {t : List J →₀ F} (h : Cert T θ t) :
    Cert (fun j => g (T j)) (fun j => f (θ j)) (wmap f t) := by
  refine ⟨?_, ?_, fun j => ?_⟩
  · rw [← map_wop_wmap f f (fun _ => rfl), h.1, map_one]
  · rw [← map_wop_wmap f g hg]; exact h.2.1.map g
  · obtain ⟨N, hN⟩ := h.2.2 j
    exact ⟨N, by rw [← map_wop_wmap f g hg, ← hg, ← map_sub, ← map_pow, ← map_mul, hN, map_zero]⟩
end Cert
end UpperTheory.Gal.CertificateRingHomMap
