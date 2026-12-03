-- Prove2me | solution 1 for Formalism.L2.NC.rcgGal_second
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T05:04:23.996359+00:00
-- url     : https://prove2.me/submissions/ff594a6d-348b-4f38-8fd5-9d3bf1f4ffbd

import Definitions.hex_e7.hex_0e.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_ChiDefs
import Definitions.hex_2c.hex_5b.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_RingSpecSidedEmbeddingFixedField
import Theorems.hex_ac.hex_60.Thm_Formalism_L2_NC_artGal_anti
import Theorems.hex_a1.hex_15.Thm_Formalism_L2_NC_artGal_ker
import Theorems.hex_f0.hex_8d.Thm_Formalism_L2_NC_artGal_surj
import Theorems.hex_7a.hex_2b.Thm_Formalism_L2_NC_artGal_unr
import Theorems.hex_3c.hex_47.Thm_Formalism_L2_NC_rcgGal_finite
import Theorems.hex_09.hex_df.Thm_Formalism_L2_NC_rcgGal_lpow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain
open Formalism Formalism.L2 Formalism.L2.NC
namespace Formalism.L2.NC
theorem _root_.solution (D : D7) (s : D.ntw.Tw) (Q : Finset (HeightOneSpectrum (𝓞 D.host.E)))
    (hQ : ∀ v ∈ Q, v ∉ placesOver D.host.E (D.ntw.l s)) :
    Finite (RCGGal D.ntw.cc (D.ntw.l s) (Q : Set (HeightOneSpectrum (𝓞 D.host.E)))) ∧
      (∀ x : RCGGal D.ntw.cc (D.ntw.l s) (Q : Set (HeightOneSpectrum (𝓞 D.host.E))), ∃ n : ℕ, x ^ (D.ntw.l s ^ n) = 1) ∧
      IsOpen ((artGal D.ntw.cc (D.ntw.l s) (Q : Set (HeightOneSpectrum (𝓞 D.host.E)))).ker : Set (G D.host.E D.nd.Om)) ∧
      AntiHom D.ntw.cc (artGal D.ntw.cc (D.ntw.l s) (Q : Set (HeightOneSpectrum (𝓞 D.host.E)))) ∧
      UnrOut (artGal D.ntw.cc (D.ntw.l s) (Q : Set (HeightOneSpectrum (𝓞 D.host.E)))) (Q : Set (HeightOneSpectrum (𝓞 D.host.E))) ∧
      Function.Surjective (artGal D.ntw.cc (D.ntw.l s) (Q : Set (HeightOneSpectrum (𝓞 D.host.E)))) :=
  have hO : IsOpen ((rcgKer D.ntw.cc (D.ntw.l s) (Q : Set (HeightOneSpectrum (𝓞 D.host.E))) : Subgroup _) :
      Set (G D.host.E D.nd.Om)) := by
    rw [← art_ker D s Q hQ]
    exact D.ntw.art_cont s Q
  ⟨rcgGal_finite _ _ _ hO, rcgGal_lpow _ _ _ hO, by rw [artGal_ker]; exact hO, artGal_anti _ _ _, artGal_unr _ _ _,
    artGal_surj _ _ _⟩
end Formalism.L2.NC
