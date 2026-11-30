-- Prove2me | Definitions.hex_07.hex_d8.Def_CK_GeneralCK_Certificates_E8TAxisProd0621Certified__21_q00_q01
-- name    : CK_GeneralCK_Certificates_E8TAxisProd0621Certified__21_q00_q01
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-09-30T21:02:28.061984+00:00
-- url     : https://prove2.me/theorems/07d8f9bc-3085-4b8f-ac3b-8317ae7e1119
-- title:
--   Courtade–Kumar proof module `GeneralCK.Certificates.E8TAxisProd0621Certified (+20 modules: GeneralCK.Certificates.E8TAxisProd0622Certified, GeneralCK.Certificates.E8TAxisProd0623Certified…
-- statement:
--   Verbatim transplant of the Lean module `GeneralCK.Certificates.E8TAxisProd0621Certified (+20 modules: GeneralCK.Certificates.E8TAxisProd0622Certified, GeneralCK.Certificates.E8TAxisProd0623Certified, GeneralCK.Certificates.E8TAxisProd0624Certified, GeneralCK.Certificates.E8TAxisProd0625Certified, GeneralCK.Certificates.E8TAxisProd0626Certified, GeneralCK.Certificates.E8TAxisProd0627Certified, GeneralCK.Certificates.E8TAxisProd0628Certified, GeneralCK.Certificates.E8TAxisProd0629Certified, GeneralCK.Certificates.E8TAxisProd0630Certified, GeneralCK.Certificates.E8TAxisProd0631Certified, GeneralCK.Certificates.E8TAxisProd0632Certified, GeneralCK.Certificates.E8TAxisProd0633Certified, GeneralCK.Certificates.E8TAxisProd0634Certified, GeneralCK.Certificates.E8TAxisProd0635Certified, GeneralCK.Certificates.E8TAxisProd0636Certified, GeneralCK.Certificates.E8TAxisProd0637Certified, GeneralCK.Certificates.E8TAxisProd0638Certified, GeneralCK.Certificates.E8TAxisProd0639Certified, GeneralCK.Certificates.E8TAxisProd0640Certified, GeneralCK.Certificates.E8TAxisProd0641Certified) (piece 1 of 21) (piece 2 of 4)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `GeneralCK.Certificates.E8TAxisProd0621Certified (+20 modules: GeneralCK.Certificates.E8TAxisProd0622Certified, GeneralCK.Certificates.E8TAxisProd0623Certified, GeneralCK.Certificates.E8TAxisProd0624Certified, GeneralCK.Certificates.E8TAxisProd0625Certified, GeneralCK.Certificates.E8TAxisProd0626Certified, GeneralCK.Certificates.E8TAxisProd0627Certified, GeneralCK.Certificates.E8TAxisProd0628Certified, GeneralCK.Certificates.E8TAxisProd0629Certified, GeneralCK.Certificates.E8TAxisProd0630Certified, GeneralCK.Certificates.E8TAxisProd0631Certified, GeneralCK.Certificates.E8TAxisProd0632Certified, GeneralCK.Certificates.E8TAxisProd0633Certified, GeneralCK.Certificates.E8TAxisProd0634Certified, GeneralCK.Certificates.E8TAxisProd0635Certified, GeneralCK.Certificates.E8TAxisProd0636Certified, GeneralCK.Certificates.E8TAxisProd0637Certified, GeneralCK.Certificates.E8TAxisProd0638Certified, GeneralCK.Certificates.E8TAxisProd0639Certified, GeneralCK.Certificates.E8TAxisProd0640Certified, GeneralCK.Certificates.E8TAxisProd0641Certified) (piece 1 of 21) (piece 2 of 4)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module GeneralCK.Certificates.E8TAxisProd0621Certified (+20 modules: GeneralCK.Certificates.E8TAxisProd0622Certified, GeneralCK.Certificates.E8TAxisProd0623Certified, GeneralCK.Certificates.E8TAxisProd0624Certified, GeneralCK.Certificates.E8TAxisProd0625Certified, GeneralCK.Certificates.E8TAxisProd0626Certified, GeneralCK.Certificates.E8TAxisProd0627Certified, GeneralCK.Certificates.E8TAxisProd0628Certified, GeneralCK.Certificates.E8TAxisProd0629Certified, GeneralCK.Certificates.E8TAxisProd0630Certified, GeneralCK.Certificates.E8TAxisProd0631Certified, GeneralCK.Certificates.E8TAxisProd0632Certified, GeneralCK.Certificates.E8TAxisProd0633Certified, GeneralCK.Certificates.E8TAxisProd0634Certified, GeneralCK.Certificates.E8TAxisProd0635Certified, GeneralCK.Certificates.E8TAxisProd0636Certified, GeneralCK.Certificates.E8TAxisProd0637Certified, GeneralCK.Certificates.E8TAxisProd0638Certified, GeneralCK.Certificates.E8TAxisProd0639Certified, GeneralCK.Certificates.E8TAxisProd0640Certified, GeneralCK.Certificates.E8TAxisProd0641Certified) (piece 1 of 21) (piece 2 of 4) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/GeneralCK/Certificates/E8TAxisProd0621Certified (+20 modules: GeneralCK/Certificates/E8TAxisProd0622Certified, GeneralCK/Certificates/E8TAxisProd0623Certified, GeneralCK/Certificates/E8TAxisProd0624Certified, GeneralCK/Certificates/E8TAxisProd0625Certified, GeneralCK/Certificates/E8TAxisProd0626Certified, GeneralCK/Certificates/E8TAxisProd0627Certified, GeneralCK/Certificates/E8TAxisProd0628Certified, GeneralCK/Certificates/E8TAxisProd0629Certified, GeneralCK/Certificates/E8TAxisProd0630Certified, GeneralCK/Certificates/E8TAxisProd0631Certified, GeneralCK/Certificates/E8TAxisProd0632Certified, GeneralCK/Certificates/E8TAxisProd0633Certified, GeneralCK/Certificates/E8TAxisProd0634Certified, GeneralCK/Certificates/E8TAxisProd0635Certified, GeneralCK/Certificates/E8TAxisProd0636Certified, GeneralCK/Certificates/E8TAxisProd0637Certified, GeneralCK/Certificates/E8TAxisProd0638Certified, GeneralCK/Certificates/E8TAxisProd0639Certified, GeneralCK/Certificates/E8TAxisProd0640Certified, GeneralCK/Certificates/E8TAxisProd0641Certified) (piece 1 of 21) (piece 2 of 4).lean)

import Definitions.hex_5e.hex_b6.Def_CK_GeneralCK_Certificates_E8TAxisProd0621Certified__21_q00_q00

namespace GeneralCK.Certificates.E8TAxisProd0621Certified
open GeneralCK Set E8TAxisDeltaDirectionalJet E8TAxisMixedCoefficients
open E8TAxisGeneralCenteredTaylor E8TAxisPartitionKernel
open E8TAxisProd0621Geometry E8TAxisProd0621CertifiedArithmetic
theorem wholeBoxes_contains {s t : ℝ} (h : InCell s t) : wholeBoxes.ContainsAt s t := by
  rcases h with ⟨hsl, hsu, htl, htu⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨a, ha, hpos, hy⟩ := E8TAxisProd0621EndpointWitnesses.wholeA_covers_slope
      (s := t) ⟨htl, htu⟩
    have hh := E8TAxisProd0621GraphWholeA.qJetBox_contains ha hpos
    rwa [hy] at hh
  · obtain ⟨a, ha, hpos, hy⟩ := E8TAxisProd0621EndpointWitnesses.wholeB_covers_slope
      (s := 2*s+t) ⟨by linarith, by linarith⟩
    have hh := E8TAxisProd0621GraphWholeB.qJetBox_contains ha hpos
    rwa [hy] at hh
  · obtain ⟨a, ha, hpos, hy⟩ := E8TAxisProd0621EndpointWitnesses.wholeC_covers_slope
      (s := s+t) ⟨by linarith, by linarith⟩
    have hh := E8TAxisProd0621GraphWholeC.qJetBox_contains ha hpos
    rwa [hy] at hh
  · obtain ⟨a, ha, hpos, hy⟩ := E8TAxisProd0621EndpointWitnesses.wholeD_covers_slope
      (s := s) ⟨hsl, hsu⟩
    have hh := E8TAxisProd0621GraphWholeD.qJetBox_contains ha hpos
    rwa [hy] at hh

end GeneralCK.Certificates.E8TAxisProd0621Certified


