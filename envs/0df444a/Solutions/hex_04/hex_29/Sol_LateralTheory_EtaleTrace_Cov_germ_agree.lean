-- Prove2me | solution 1 for LateralTheory.EtaleTrace.Cov.germ_agree
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:59:36.26028+00:00
-- url     : https://prove2.me/submissions/1a8c5e47-af92-43e2-ae9e-206d9ef36d19

import Definitions.hex_9f.hex_bd.Def_Development_EtaleCohomology_EtaleTrace_GenOutGluePf
import Definitions.hex_93.hex_0c.Def_Development_EtaleCohomology_EtaleTrace_GenOnAgreePf
import Theorems.hex_d4.hex_b5.Thm_LateralTheory_EtaleTrace_Cov_pn_nbhd
import Theorems.hex_8f.hex_8f.Thm_LateralTheory_EtaleTrace_Cov_genOn_value
import Theorems.hex_36.hex_35.Thm_LateralTheory_EtaleTrace_Cov_transfer

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
open LateralTheory LateralTheory.EtaleTrace LateralTheory.EtaleTrace.Cov
variable {k : Type} [Field k] {N : ℕ}
namespace LateralTheory.EtaleTrace.Cov
theorem _root_.solution {X : Scheme.{0}} [IsIntegral X] (p : X ⟶ S k) (w : Fin (N + 1) → X.functionField)
    (U U' : X.Opens) (πU : U.toScheme ⟶ PN k N) (πU' : U'.toScheme ⟶ PN k N)
    (hG : GenOn p w U πU) (hG' : GenOn p w U' πU') (hη : genericPoint X ∈ U) (hη' : genericPoint X ∈ U')
    (W : (PN k N).Opens) (hy : πU ⟨genericPoint X, hη⟩ ∈ W) (hy' : πU' ⟨genericPoint X, hη'⟩ ∈ W) (s : Γ(PN k N, W)) :
    (πU.stalkMap ⟨genericPoint X, hη⟩ ≫ inv (U.ι.stalkMap ⟨genericPoint X, hη⟩)).hom ((PN k N).presheaf.germ W _ hy s) =
    (πU'.stalkMap ⟨genericPoint X, hη'⟩ ≫ inv (U'.ι.stalkMap ⟨genericPoint X, hη'⟩)).hom
      ((PN k N).presheaf.germ W _ hy' s) := by
  obtain ⟨n, hn, F, hF, hyF, hFW⟩ := pn_nbhd _ W hy
  have hyF' := transfer p w U U' πU πU' hG hG' hη hη' hn F hF hyF
  rw [← (PN k N).presheaf.germ_res_apply (homOfLE hFW) _ hyF s,
    ← (PN k N).presheaf.germ_res_apply (homOfLE hFW) _ hyF' s]
  set t := (PN k N).presheaf.map (homOfLE hFW).op s
  have ht : Proj.awayToSection _ F ((Proj.basicOpenIsoAway _ F hF hn).inv t) = t := by
    show ((Proj.basicOpenIsoAway _ F hF hn).inv ≫ (Proj.basicOpenIsoAway _ F hF hn).hom) t = t
    rw [Iso.inv_hom_id]; rfl
  obtain ⟨m, g, hg, hmk⟩ := HomogeneousLocalization.Away.mk_surjective _ hF ((Proj.basicOpenIsoAway _ F hF hn).inv t)
  rw [← ht, ← hmk, genOn_value p w U πU hG hη hn F hF hyF m g hg, genOn_value p w U' πU' hG' hη' hn F hF hyF' m g hg]
end LateralTheory.EtaleTrace.Cov
