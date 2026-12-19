-- Prove2me | Definitions.hex_6b.hex_e3.Def_PG246_RightSparse
-- name    : PG246_RightSparse
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-18T20:23:54.88587+00:00
-- url     : https://prove2.me/theorems/6be36548-fcde-5378-a00b-092043a7458d
-- title:
--   Finite checks for the 172 marginal rows and their sparse transform
-- statement:
--   The predicates check key ranges, feature signatures, locations, transform values, radial factors, source keys and signed contractions for the marginal quadratic form.
-- source:
--   Axiom Math, PrimeGapsLib (Apache 2.0), https://github.com/AxiomMath/PrimeGapsLib/tree/1faa7b14e82ddebc2772dfb9153922f01b106477/PrimeGapsCert/Gap246/RHS/Defs.lean and RHS/Data/Generated.lean, with generated data expanded into exact literals.

import Definitions.hex_c0.hex_3c.Def_PG246_RightIndex
import Definitions.hex_3e.hex_f6.Def_PG246_RightTransform
import Definitions.hex_b4.hex_82.Def_PG246_RightRadial
import Definitions.hex_c9.hex_d9.Def_PG246_StoredTotals
import Definitions.hex_c2.hex_bd.Def_PG246_PairTable
import Definitions.hex_7f.hex_7b.Def_PG246_PolynomialData

/- PrimeGapsCert.Gap246.RHS.Defs -/
section
/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/




/-! # Packed data for the packed sparse RHS certificate -/


namespace PrimeGaps.Gap246

/-- The raw packed-key check for one 256-entry RHS block. -/
@[reducible] def CertRhsKeysBlockCorrect (block : Nat) : Prop :=
  cert246Data.rhsKeysRangeCheck 172 272 cert246Data.rhsKeyEnc
    (block * 256) (min 6057 ((block + 1) * 256)) = true

/-- The raw location-index check for one eight-group RHS block. -/
@[reducible] def CertRhsLocationBlockCorrect (block : Nat) : Prop :=
  cert246Data.rhsLocationIndexRangeCheck 272 6057 12 4095 cert246Data.rhsKeyEnc
    cert246Data.rhsLocationT (block * 8) (min 172 ((block + 1) * 8)) = true

/-- The raw signature-bound check for one 256-feature RHS block. -/
@[reducible] def CertRhsFeatureSignatureBlockCorrect (block : Nat) : Prop :=
  cert246Data.rhsFeatureSignatureRangeCheck 272 cert246Data.rhsFeatureEnc
    (block * 256) (min 1504 ((block + 1) * 256)) = true

/-- The raw check for one 32-entry block of the stored sparse RHS transform. -/
@[reducible] def CertRhsTransformBlockCorrect (block : Nat) : Prop :=
  cert246Data.rhsTransformCheck 7 127 384 (2 ^ 384 - 1)
    cert246Data.rhsFeatureEnc cert246Data.rhsGroupEnc cert246Data.rhsKeyEnc
    8 255 256 (2 ^ 256 - 1) 7 127 512 (2 ^ 512 - 1) (2 ^ 256 - 1)
    cert246Data.rhsTransformT cert246Data.rhsWeightT cert246Data.pairT
    (block * 32) (min 6057 ((block + 1) * 32)) = true

/-- The raw complete check for one stored sparse RHS row and all of its queried support. -/
@[reducible] def CertRhsRowCorrect (row : Nat) : Prop :=
  cert246Data.rhsRowCheck 50 172 272 102 cert246Data.rhsFeatureEnc
    cert246Data.rhsGroupEnc 12 4095 7 127 384 (2 ^ 384 - 1)
    5 31 1088 (2 ^ 1088 - 1) 8 255 256 (2 ^ 256 - 1)
    6 63 832 (2 ^ 832 - 1) cert246Data.rhsLocationT
    cert246Data.rhsTransformT cert246Data.rhsRowT cert246Data.rhsWeightT
    cert246Data.rhsRadialT row (row + 1) = true

/-- The raw check for one 32-label block of marginal-feature keys. -/
@[reducible] def CertRhsFeatureKeyBlockCorrect (block : Nat) : Prop :=
  cert246Data.rhsFeatureKeysCheck 1504 25 10 1023 10 1023
    cert246Data.sigEnc cert246Data.labelEnc cert246Data.rhsFeatureEnc
    (block * 32) (min 1295 ((block + 1) * 32)) cert246Data.rhsSourceLocationT
    cert246Data.eraseTargetT = true

/-- The raw check for one 128-entry block of the flattened RHS radial recurrence table. -/
@[reducible] def CertRhsRadialBlockCorrect (block : Nat) : Prop :=
  cert246Data.rhsRadialCheck 50 25 102 6 63 832 (2 ^ 832 - 1)
    (4998 + block * 128) (min 10404 (4998 + (block + 1) * 128))
    cert246Data.rhsRadialT = true

end PrimeGaps.Gap246
end


