-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.Gen.jp_rename
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T20:26:03.642141+00:00
-- url     : https://prove2.me/submissions/257804cf-6882-45d5-9dd5-7d87482557fa

import Definitions.hex_6c.hex_2a.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_EnGePProdRat
import Definitions.hex_7f.hex_c8.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_FacEmbDomain
import Theorems.hex_bc.hex_ca.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_Gen_fac_embDomain

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
open Formalism.MainNotions.FormalGroupSystem.Pf.Gen
namespace Formalism.MainNotions.FormalGroupSystem.Pf.Gen
theorem _root_.solution {K A Pl : Type} [CommRing K] [CommRing A] [Algebra K A] {ι : Pl → Type} (v : Pl)
    (P : MvPolynomial (ι v) A) (g : MvPowerSeries (ι v) K) :
    jp (MvPolynomial.rename (Sigma.mk v) P) (atP v g) = jp P g := by
  classical
  have hinj : Function.Injective (Sigma.mk v : ι v → Σ v, ι v) := sigma_mk_injective
  unfold jp atP
  rw [MvPolynomial.support_rename_of_injective hinj,
    Finset.sum_image (fun a _ b _ h => Finsupp.mapDomain_injective hinj h)]
  refine Finset.sum_congr rfl fun κ _ => ?_
  have he : Finsupp.mapDomain (Sigma.mk v) κ = Finsupp.embDomain (Function.Embedding.sigmaMk v) κ :=
    by rw [Finsupp.embDomain_eq_mapDomain]; rfl
  rw [MvPolynomial.coeff_rename_mapDomain _ hinj, he, fac_embDomain, MvPowerSeries.coeff_embDomain_rename]
end Formalism.MainNotions.FormalGroupSystem.Pf.Gen
