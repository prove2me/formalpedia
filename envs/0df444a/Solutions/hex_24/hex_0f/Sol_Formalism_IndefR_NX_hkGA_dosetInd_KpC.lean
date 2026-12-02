-- Prove2me | solution 1 for Formalism.IndefR.NX.hkGA_dosetInd_KpC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T14:06:03.971002+00:00
-- url     : https://prove2.me/submissions/2923aad2-e83c-4148-af1a-9b1c50abb4ae

import Definitions.hex_0e.hex_1e.Def_Formalism_LocalToGlobal_IndefiniteReal_DoubleCosetOperators_HeckeCommuteOfCompatibility
import Definitions.hex_a8.hex_3d.Def_Formalism_LocalToGlobal_HeckeThetaElements_IsHeckeElt
import Definitions.hex_c4.hex_ae.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasWeil
import Definitions.hex_72.hex_d2.Def_Formalism_LocalToGlobal_IndefiniteReal_DoubleCosetOperators_HkSplit
import Theorems.hex_2e.hex_7c.Thm_Formalism_IndefR_NX_embV_comm_Kaway
import Theorems.hex_ac.hex_57.Thm_Formalism_IndefR_NX_isDCSys_map
import Theorems.hex_24.hex_cd.Thm_Formalism_IndefR_NX_opAt_dosetInd_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.UG
open scoped TensorProduct
open Formalism Formalism.IndefR Formalism.IndefR.NX
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
open Classical
namespace Formalism.IndefR.NX
theorem _root_.solution (hP : LevSplitP D) (V : HSp D) (N : ℕ) (T : Set (HeightOneSpectrum (𝓞 D.host.F)))
    (s : ∀ v ∈ T, SplitD D v) (hT : GoodAt V N T s) {v : HeightOneSpectrum (𝓞 D.host.F)} (hv : v ∈ T)
    {α : GL (Fin V.rank) (v.adicCompletion D.host.F)} {R : Finset (GL (Fin V.rank) (v.adicCompletion D.host.F))}
    (hR : IsDCSys (Kv v V.rank) α R) {φ : GA D V → ℂ} (hφ : RightInv (Formalism.L2.NTheta.KpC V N) φ) :
    ∃ K : Subgroup (GA D V), (K : Set (GA D V)) = Formalism.L2.NTheta.KpC V N ∧
      IsDCSys K (embV V (s v hv) α) (R.image (embV V (s v hv))) ∧
      ∀ g, hkGA (splitEmbKpC hP V N T s hT) v (dosetInd ℂ (Kv v V.rank) α) φ g =
        ∑ δ ∈ R.image (embV V (s v hv)), φ (g * δ) := by
  obtain ⟨K, hK, h1, h2, h3⟩ := hP V N v (s v hv) (hT v hv).1 (hT v hv).2.1 (hT v hv).2.2
  have h4 := embV_comm_Kaway V (s v hv) K
  have hφ' : RightInv (K : Set (GA D V)) φ := by rw [hK]; exact hφ
  refine ⟨K, hK, isDCSys_map h1 inf_le_left h3 h4 h2 hR, fun g => ?_⟩
  have he : (splitEmbKpC hP V N T s hT).emb v = embV V (s v hv) := embOn_mem V s hv
  unfold hkGA
  rw [he]
  exact (opAt_dosetInd_map (embV_inj V (s v hv)) h1 inf_le_left h3 h4 h2 hR hφ' g).2
end Formalism.IndefR.NX
