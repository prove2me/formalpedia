-- Prove2me | Definitions.hex_7f.hex_41.Def_CK_GeneralCK_Certificates_Generated_LowRatioFamily_Coverage028__18_q11
-- name    : CK_GeneralCK_Certificates_Generated_LowRatioFamily_Coverage028__18_q11
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-01T16:47:33.087737+00:00
-- url     : https://prove2.me/theorems/7f41dfe2-5b09-48d3-bb35-c1672e6dd78d
-- title:
--   Courtade–Kumar proof module `GeneralCK.Certificates.Generated.LowRatioFamily.Coverage028 (+17 modules: GeneralCK.Certificates.Generated.LowRatioFamily.Coverage029, GeneralCK.Certificates.…
-- statement:
--   Verbatim transplant of the Lean module `GeneralCK.Certificates.Generated.LowRatioFamily.Coverage028 (+17 modules: GeneralCK.Certificates.Generated.LowRatioFamily.Coverage029, GeneralCK.Certificates.Generated.LowRatioFamily.Coverage030, GeneralCK.Certificates.Generated.LowRatioFamily.Coverage031, GeneralCK.Certificates.Generated.LowRatioFamily.Coverage032, GeneralCK.Certificates.Generated.LowRatioFamily.Coverage033, GeneralCK.Certificates.Generated.LowRatioFamily.Coverage034, GeneralCK.Certificates.Generated.LowRatioFamily.Coverage035, GeneralCK.Certificates.Generated.LowRatioFamily.Coverage036, GeneralCK.Certificates.Generated.LowRatioFamily.Coverage037, GeneralCK.Certificates.Generated.LowRatioFamily.Coverage038, GeneralCK.Certificates.Generated.LowRatioFamily.Coverage039, GeneralCK.Certificates.Generated.LowRatioFamily.Coverage040, GeneralCK.Certificates.Generated.LowRatioFamily.Coverage041, GeneralCK.Certificates.Generated.LowRatioFamily.Coverage042, GeneralCK.Certificates.Generated.LowRatioFamily.Coverage043, GeneralCK.Certificates.Generated.LowRatioFamily.Coverage044, GeneralCK.Certificates.Generated.LowRatioFamily.Coverage045) (piece 12 of 18)` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `GeneralCK.Certificates.Generated.LowRatioFamily.Coverage028 (+17 modules: GeneralCK.Certificates.Generated.LowRatioFamily.Coverage029, GeneralCK.Certificates.Generated.LowRatioFamily.Coverage030, GeneralCK.Certificates.Generated.LowRatioFamily.Coverage031, GeneralCK.Certificates.Generated.LowRatioFamily.Coverage032, GeneralCK.Certificates.Generated.LowRatioFamily.Coverage033, GeneralCK.Certificates.Generated.LowRatioFamily.Coverage034, GeneralCK.Certificates.Generated.LowRatioFamily.Coverage035, GeneralCK.Certificates.Generated.LowRatioFamily.Coverage036, GeneralCK.Certificates.Generated.LowRatioFamily.Coverage037, GeneralCK.Certificates.Generated.LowRatioFamily.Coverage038, GeneralCK.Certificates.Generated.LowRatioFamily.Coverage039, GeneralCK.Certificates.Generated.LowRatioFamily.Coverage040, GeneralCK.Certificates.Generated.LowRatioFamily.Coverage041, GeneralCK.Certificates.Generated.LowRatioFamily.Coverage042, GeneralCK.Certificates.Generated.LowRatioFamily.Coverage043, GeneralCK.Certificates.Generated.LowRatioFamily.Coverage044, GeneralCK.Certificates.Generated.LowRatioFamily.Coverage045) (piece 12 of 18)` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module GeneralCK.Certificates.Generated.LowRatioFamily.Coverage028 (+17 modules: GeneralCK.Certificates.Generated.LowRatioFamily.Coverage029, GeneralCK.Certificates.Generated.LowRatioFamily.Coverage030, GeneralCK.Certificates.Generated.LowRatioFamily.Coverage031, GeneralCK.Certificates.Generated.LowRatioFamily.Coverage032, GeneralCK.Certificates.Generated.LowRatioFamily.Coverage033, GeneralCK.Certificates.Generated.LowRatioFamily.Coverage034, GeneralCK.Certificates.Generated.LowRatioFamily.Coverage035, GeneralCK.Certificates.Generated.LowRatioFamily.Coverage036, GeneralCK.Certificates.Generated.LowRatioFamily.Coverage037, GeneralCK.Certificates.Generated.LowRatioFamily.Coverage038, GeneralCK.Certificates.Generated.LowRatioFamily.Coverage039, GeneralCK.Certificates.Generated.LowRatioFamily.Coverage040, GeneralCK.Certificates.Generated.LowRatioFamily.Coverage041, GeneralCK.Certificates.Generated.LowRatioFamily.Coverage042, GeneralCK.Certificates.Generated.LowRatioFamily.Coverage043, GeneralCK.Certificates.Generated.LowRatioFamily.Coverage044, GeneralCK.Certificates.Generated.LowRatioFamily.Coverage045) (piece 12 of 18) (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/GeneralCK/Certificates/Generated/LowRatioFamily/Coverage028 (+17 modules: GeneralCK/Certificates/Generated/LowRatioFamily/Coverage029, GeneralCK/Certificates/Generated/LowRatioFamily/Coverage030, GeneralCK/Certificates/Generated/LowRatioFamily/Coverage031, GeneralCK/Certificates/Generated/LowRatioFamily/Coverage032, GeneralCK/Certificates/Generated/LowRatioFamily/Coverage033, GeneralCK/Certificates/Generated/LowRatioFamily/Coverage034, GeneralCK/Certificates/Generated/LowRatioFamily/Coverage035, GeneralCK/Certificates/Generated/LowRatioFamily/Coverage036, GeneralCK/Certificates/Generated/LowRatioFamily/Coverage037, GeneralCK/Certificates/Generated/LowRatioFamily/Coverage038, GeneralCK/Certificates/Generated/LowRatioFamily/Coverage039, GeneralCK/Certificates/Generated/LowRatioFamily/Coverage040, GeneralCK/Certificates/Generated/LowRatioFamily/Coverage041, GeneralCK/Certificates/Generated/LowRatioFamily/Coverage042, GeneralCK/Certificates/Generated/LowRatioFamily/Coverage043, GeneralCK/Certificates/Generated/LowRatioFamily/Coverage044, GeneralCK/Certificates/Generated/LowRatioFamily/Coverage045) (piece 12 of 18).lean)

import Definitions.hex_64.hex_ff.Def_CK_GeneralCK_Certificates_Generated_LowRatioFamily_Coverage028__18_q10
import Definitions.hex_f1.hex_99.Def_CK_GeneralCK_Certificates_Generated_LowRatioFamily_Cell0621__6
import Definitions.hex_29.hex_b9.Def_CK_GeneralCK_Certificates_Generated_LowRatioFamily_Cell0627__6
import Definitions.hex_0a.hex_db.Def_CK_GeneralCK_Certificates_Generated_LowRatioFamily_Cell0633__6
import Definitions.hex_13.hex_b4.Def_CK_GeneralCK_Certificates_Generated_LowRatioFamily_Cell0639__6

-- ===== source module GeneralCK.Certificates.Generated.LowRatioFamily.Coverage039 =====
section
namespace GeneralCK.Certificates.LowRatioFamily
open GeneralCK.Certificates.Reflection GeneralCK.Reflection.SmallRatio
theorem cover_624_625 {a z : ℝ} (ha : a ∈ Set.Icc (131 / 500) (263 / 1000))
    (hz : z ∈ Set.Ioc (0:ℝ) (1/1000)) : 0 < GeneralCK.Reflection.curvature a (a*z) := by
  rcases le_total a ((21 / 80):ℝ) with hl | hr
  · exact curvature_leaf_624 ⟨ha.1,hl⟩ hz
  · exact curvature_leaf_625 ⟨hr,ha.2⟩ hz
theorem cover_626_627 {a z : ℝ} (ha : a ∈ Set.Icc (263 / 1000) (33 / 125))
    (hz : z ∈ Set.Ioc (0:ℝ) (1/1000)) : 0 < GeneralCK.Reflection.curvature a (a*z) := by
  rcases le_total a ((527 / 2000):ℝ) with hl | hr
  · exact curvature_leaf_626 ⟨ha.1,hl⟩ hz
  · exact curvature_leaf_627 ⟨hr,ha.2⟩ hz
theorem cover_624_627 {a z : ℝ} (ha : a ∈ Set.Icc (131 / 500) (33 / 125))
    (hz : z ∈ Set.Ioc (0:ℝ) (1/1000)) : 0 < GeneralCK.Reflection.curvature a (a*z) := by
  rcases le_total a ((263 / 1000):ℝ) with hl | hr
  · exact cover_624_625 ⟨ha.1,hl⟩ hz
  · exact cover_626_627 ⟨hr,ha.2⟩ hz
theorem cover_628_629 {a z : ℝ} (ha : a ∈ Set.Icc (33 / 125) (53 / 200))
    (hz : z ∈ Set.Ioc (0:ℝ) (1/1000)) : 0 < GeneralCK.Reflection.curvature a (a*z) := by
  rcases le_total a ((529 / 2000):ℝ) with hl | hr
  · exact curvature_leaf_628 ⟨ha.1,hl⟩ hz
  · exact curvature_leaf_629 ⟨hr,ha.2⟩ hz
theorem cover_630_631 {a z : ℝ} (ha : a ∈ Set.Icc (53 / 200) (133 / 500))
    (hz : z ∈ Set.Ioc (0:ℝ) (1/1000)) : 0 < GeneralCK.Reflection.curvature a (a*z) := by
  rcases le_total a ((531 / 2000):ℝ) with hl | hr
  · exact curvature_leaf_630 ⟨ha.1,hl⟩ hz
  · exact curvature_leaf_631 ⟨hr,ha.2⟩ hz
theorem cover_628_631 {a z : ℝ} (ha : a ∈ Set.Icc (33 / 125) (133 / 500))
    (hz : z ∈ Set.Ioc (0:ℝ) (1/1000)) : 0 < GeneralCK.Reflection.curvature a (a*z) := by
  rcases le_total a ((53 / 200):ℝ) with hl | hr
  · exact cover_628_629 ⟨ha.1,hl⟩ hz
  · exact cover_630_631 ⟨hr,ha.2⟩ hz
theorem cover_624_631 {a z : ℝ} (ha : a ∈ Set.Icc (131 / 500) (133 / 500))
    (hz : z ∈ Set.Ioc (0:ℝ) (1/1000)) : 0 < GeneralCK.Reflection.curvature a (a*z) := by
  rcases le_total a ((33 / 125):ℝ) with hl | hr
  · exact cover_624_627 ⟨ha.1,hl⟩ hz
  · exact cover_628_631 ⟨hr,ha.2⟩ hz
theorem cover_632_633 {a z : ℝ} (ha : a ∈ Set.Icc (133 / 500) (267 / 1000))
    (hz : z ∈ Set.Ioc (0:ℝ) (1/1000)) : 0 < GeneralCK.Reflection.curvature a (a*z) := by
  rcases le_total a ((533 / 2000):ℝ) with hl | hr
  · exact curvature_leaf_632 ⟨ha.1,hl⟩ hz
  · exact curvature_leaf_633 ⟨hr,ha.2⟩ hz
theorem cover_634_635 {a z : ℝ} (ha : a ∈ Set.Icc (267 / 1000) (67 / 250))
    (hz : z ∈ Set.Ioc (0:ℝ) (1/1000)) : 0 < GeneralCK.Reflection.curvature a (a*z) := by
  rcases le_total a ((107 / 400):ℝ) with hl | hr
  · exact curvature_leaf_634 ⟨ha.1,hl⟩ hz
  · exact curvature_leaf_635 ⟨hr,ha.2⟩ hz
theorem cover_632_635 {a z : ℝ} (ha : a ∈ Set.Icc (133 / 500) (67 / 250))
    (hz : z ∈ Set.Ioc (0:ℝ) (1/1000)) : 0 < GeneralCK.Reflection.curvature a (a*z) := by
  rcases le_total a ((267 / 1000):ℝ) with hl | hr
  · exact cover_632_633 ⟨ha.1,hl⟩ hz
  · exact cover_634_635 ⟨hr,ha.2⟩ hz
theorem cover_636_637 {a z : ℝ} (ha : a ∈ Set.Icc (67 / 250) (269 / 1000))
    (hz : z ∈ Set.Ioc (0:ℝ) (1/1000)) : 0 < GeneralCK.Reflection.curvature a (a*z) := by
  rcases le_total a ((537 / 2000):ℝ) with hl | hr
  · exact curvature_leaf_636 ⟨ha.1,hl⟩ hz
  · exact curvature_leaf_637 ⟨hr,ha.2⟩ hz
theorem cover_638_639 {a z : ℝ} (ha : a ∈ Set.Icc (269 / 1000) (27 / 100))
    (hz : z ∈ Set.Ioc (0:ℝ) (1/1000)) : 0 < GeneralCK.Reflection.curvature a (a*z) := by
  rcases le_total a ((539 / 2000):ℝ) with hl | hr
  · exact curvature_leaf_638 ⟨ha.1,hl⟩ hz
  · exact curvature_leaf_639 ⟨hr,ha.2⟩ hz
theorem cover_636_639 {a z : ℝ} (ha : a ∈ Set.Icc (67 / 250) (27 / 100))
    (hz : z ∈ Set.Ioc (0:ℝ) (1/1000)) : 0 < GeneralCK.Reflection.curvature a (a*z) := by
  rcases le_total a ((269 / 1000):ℝ) with hl | hr
  · exact cover_636_637 ⟨ha.1,hl⟩ hz
  · exact cover_638_639 ⟨hr,ha.2⟩ hz
theorem cover_632_639 {a z : ℝ} (ha : a ∈ Set.Icc (133 / 500) (27 / 100))
    (hz : z ∈ Set.Ioc (0:ℝ) (1/1000)) : 0 < GeneralCK.Reflection.curvature a (a*z) := by
  rcases le_total a ((67 / 250):ℝ) with hl | hr
  · exact cover_632_635 ⟨ha.1,hl⟩ hz
  · exact cover_636_639 ⟨hr,ha.2⟩ hz
theorem cover_624_639 {a z : ℝ} (ha : a ∈ Set.Icc (131 / 500) (27 / 100))
    (hz : z ∈ Set.Ioc (0:ℝ) (1/1000)) : 0 < GeneralCK.Reflection.curvature a (a*z) := by
  rcases le_total a ((133 / 500):ℝ) with hl | hr
  · exact cover_624_631 ⟨ha.1,hl⟩ hz
  · exact cover_632_639 ⟨hr,ha.2⟩ hz

end GeneralCK.Certificates.LowRatioFamily

end


