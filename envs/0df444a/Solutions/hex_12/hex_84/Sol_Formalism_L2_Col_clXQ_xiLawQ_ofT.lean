-- Prove2me | solution 1 for Formalism.L2.Col.clXQ_xiLawQ_ofT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-11T16:52:59.39805+00:00
-- url     : https://prove2.me/submissions/7533061c-1cc9-4263-ab57-53df29e7ed4b

import Definitions.hex_7b.hex_67.Def_Formalism_LocalToGlobal_Columns_UnfoldingPhiCompLeftUnipotentSource
import Definitions.hex_15.hex_c8.Def_Formalism_LocalToGlobal_Columns_FreePointColumnFormula
import Definitions.hex_09.hex_36.Def_Formalism_LocalToGlobal_Columns_ClXQSrcEvHolds
import Theorems.hex_5d.hex_b1.Thm_Formalism_L2_Col_clS_covS
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_d4.hex_fb.Thm_Formalism_L2_Col_clXQ_xiLawQ_of
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Ker
variable {X : Fields} {Pr : Primes X} {R : Ranks} {Ch : Chars X Pr R.m}
  {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ} {mu : Tup X.F X.E X.K S}
  {cst : LocCst X (rowSG Pr sel mu)}
namespace Formalism.L2.Col
theorem _root_.solution {L : ChIdx X Pr R (QE sel (mu : Chr X.F X.E X.K))} {G : ChGlob X R.m} {m2 : ℕ} (hCT : TruncatedUnfoldingChangeOfVarsTarget)
    (hok : L.Ok Ch sel mu cst G m2) (hd : ∀ w : rowSG Pr sel mu, w.1 ∉ Pr.vGs → TwDegOne X w.1)
    (hb : ∀ j (b : L.β j) (w : rowSG Pr sel mu), w.1 ∉ Pr.vGs → TwBdd (Pr := Pr) j w.1 (L.h j b w))
    (hD : ∀ w : rowSG Pr sel mu, w.1 ∉ Pr.vGs → m2 ≤ cst.D w) {i : ℕ} (hi : i < m2) (al : L.β i) (be : L.β (i + 1)) :
    XiLawQ Ch sel mu cst L i al be :=
  clXQ_xiLawQ_of hCT clS_covS hok hd hb hD hi al be
end Formalism.L2.Col
