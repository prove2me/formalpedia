-- Prove2me | Definitions.hex_d5.hex_ed.Def_CK_GeneralCK_Certificates_ReflectionSmallBiasContactDegree18Checks1
-- name    : CK_GeneralCK_Certificates_ReflectionSmallBiasContactDegree18Checks1
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-09-29T06:18:38.408206+00:00
-- url     : https://prove2.me/theorems/d5edaa8f-62df-4ae6-aa2b-69cac922b479
-- title:
--   Courtade–Kumar proof module `GeneralCK.Certificates.ReflectionSmallBiasContactDegree18Checks1` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `GeneralCK.Certificates.ReflectionSmallBiasContactDegree18Checks1` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `GeneralCK.Certificates.ReflectionSmallBiasContactDegree18Checks1` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module GeneralCK.Certificates.ReflectionSmallBiasContactDegree18Checks1 (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/GeneralCK/Certificates/ReflectionSmallBiasContactDegree18Checks1.lean)

import Definitions.hex_d7.hex_d1.Def_CK_GeneralCK_Certificates_ReflectionSmallBiasContactDegree18Data

-- ===== source module GeneralCK.Certificates.ReflectionSmallBiasContactDegree18Checks1 =====
section

namespace GeneralCK.Reflection.SmallBiasContactDegrees

open SmallBiasPolynomial SmallBiasJet SmallBiasPerspectiveJet
open SmallBiasHalfSumPowers SmallBiasBivariateBase SmallBiasBivariateInverse

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem body18_raw_bound : fineBound 48 body18_raw = true := by
  decide +kernel

theorem body18_result_bound : fineBound 48 body18 = true := by
  decide +kernel

theorem body18_degree0 : equalityCheck (finePart 0 body18_raw) (finePart 0 body18) = true := by
  decide +kernel

theorem body18_degree1 : equalityCheck (finePart 1 body18_raw) (finePart 1 body18) = true := by
  decide +kernel

theorem body18_degree2 : equalityCheck (finePart 2 body18_raw) (finePart 2 body18) = true := by
  decide +kernel

theorem body18_degree3 : equalityCheck (finePart 3 body18_raw) (finePart 3 body18) = true := by
  decide +kernel

theorem body18_degree4 : equalityCheck (finePart 4 body18_raw) (finePart 4 body18) = true := by
  decide +kernel

theorem body18_degree5 : equalityCheck (finePart 5 body18_raw) (finePart 5 body18) = true := by
  decide +kernel

theorem body18_degree6 : equalityCheck (finePart 6 body18_raw) (finePart 6 body18) = true := by
  decide +kernel

theorem body18_degree7 : equalityCheck (finePart 7 body18_raw) (finePart 7 body18) = true := by
  decide +kernel

theorem body18_degree8 : equalityCheck (finePart 8 body18_raw) (finePart 8 body18) = true := by
  decide +kernel

theorem body18_degree9 : equalityCheck (finePart 9 body18_raw) (finePart 9 body18) = true := by
  decide +kernel

theorem body18_degree10 : equalityCheck (finePart 10 body18_raw) (finePart 10 body18) = true := by
  decide +kernel

theorem body18_degree11 : equalityCheck (finePart 11 body18_raw) (finePart 11 body18) = true := by
  decide +kernel

theorem body18_degree12 : equalityCheck (finePart 12 body18_raw) (finePart 12 body18) = true := by
  decide +kernel

theorem body18_degree13 : equalityCheck (finePart 13 body18_raw) (finePart 13 body18) = true := by
  decide +kernel

theorem body18_degree14 : equalityCheck (finePart 14 body18_raw) (finePart 14 body18) = true := by
  decide +kernel

theorem body18_degree15 : equalityCheck (finePart 15 body18_raw) (finePart 15 body18) = true := by
  decide +kernel

theorem body18_degree16 : equalityCheck (finePart 16 body18_raw) (finePart 16 body18) = true := by
  decide +kernel

theorem body18_degree17 : equalityCheck (finePart 17 body18_raw) (finePart 17 body18) = true := by
  decide +kernel

theorem body18_degree18 : equalityCheck (finePart 18 body18_raw) (finePart 18 body18) = true := by
  decide +kernel

theorem body18_degree19 : equalityCheck (finePart 19 body18_raw) (finePart 19 body18) = true := by
  decide +kernel

theorem body18_degree20 : equalityCheck (finePart 20 body18_raw) (finePart 20 body18) = true := by
  decide +kernel

theorem body18_degree21 : equalityCheck (finePart 21 body18_raw) (finePart 21 body18) = true := by
  decide +kernel

theorem body18_degree22 : equalityCheck (finePart 22 body18_raw) (finePart 22 body18) = true := by
  decide +kernel

theorem body18_degree23 : equalityCheck (finePart 23 body18_raw) (finePart 23 body18) = true := by
  decide +kernel

theorem body18_degree24 : equalityCheck (finePart 24 body18_raw) (finePart 24 body18) = true := by
  decide +kernel

theorem body18_degree25 : equalityCheck (finePart 25 body18_raw) (finePart 25 body18) = true := by
  decide +kernel

theorem body18_degree26 : equalityCheck (finePart 26 body18_raw) (finePart 26 body18) = true := by
  decide +kernel

theorem body18_degree27 : equalityCheck (finePart 27 body18_raw) (finePart 27 body18) = true := by
  decide +kernel

theorem body18_degree28 : equalityCheck (finePart 28 body18_raw) (finePart 28 body18) = true := by
  decide +kernel

theorem body18_degree29 : equalityCheck (finePart 29 body18_raw) (finePart 29 body18) = true := by
  decide +kernel

theorem body18_degree30 : equalityCheck (finePart 30 body18_raw) (finePart 30 body18) = true := by
  decide +kernel

theorem body18_degree31 : equalityCheck (finePart 31 body18_raw) (finePart 31 body18) = true := by
  decide +kernel

theorem body18_degree32 : equalityCheck (finePart 32 body18_raw) (finePart 32 body18) = true := by
  decide +kernel

theorem body18_degree33 : equalityCheck (finePart 33 body18_raw) (finePart 33 body18) = true := by
  decide +kernel

theorem body18_degree34 : equalityCheck (finePart 34 body18_raw) (finePart 34 body18) = true := by
  decide +kernel

theorem body18_degree35 : equalityCheck (finePart 35 body18_raw) (finePart 35 body18) = true := by
  decide +kernel

theorem body18_degree36 : equalityCheck (finePart 36 body18_raw) (finePart 36 body18) = true := by
  decide +kernel

theorem body18_degree37 : equalityCheck (finePart 37 body18_raw) (finePart 37 body18) = true := by
  decide +kernel

theorem body18_degree38 : equalityCheck (finePart 38 body18_raw) (finePart 38 body18) = true := by
  decide +kernel

theorem body18_degree39 : equalityCheck (finePart 39 body18_raw) (finePart 39 body18) = true := by
  decide +kernel

theorem body18_degree40 : equalityCheck (finePart 40 body18_raw) (finePart 40 body18) = true := by
  decide +kernel

theorem body18_degree41 : equalityCheck (finePart 41 body18_raw) (finePart 41 body18) = true := by
  decide +kernel

theorem body18_degree42 : equalityCheck (finePart 42 body18_raw) (finePart 42 body18) = true := by
  decide +kernel

theorem body18_degree43 : equalityCheck (finePart 43 body18_raw) (finePart 43 body18) = true := by
  decide +kernel

theorem body18_degree44 : equalityCheck (finePart 44 body18_raw) (finePart 44 body18) = true := by
  decide +kernel

theorem body18_degree45 : equalityCheck (finePart 45 body18_raw) (finePart 45 body18) = true := by
  decide +kernel

theorem body18_degree46 : equalityCheck (finePart 46 body18_raw) (finePart 46 body18) = true := by
  decide +kernel

theorem body18_degree47 : equalityCheck (finePart 47 body18_raw) (finePart 47 body18) = true := by
  decide +kernel


end GeneralCK.Reflection.SmallBiasContactDegrees

end


