-- Prove2me | Definitions.hex_59.hex_9a.Def_Prove2MeUncountableTripleRainbow
-- name    : Prove2MeUncountableTripleRainbow
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T03:24:49.580255+00:00
-- url     : https://prove2.me/theorems/599ac735-cf79-5010-b0e7-09d26b8a8873
-- title:
--   Zhang’s two-bounded coloring of uncountable triples with no uncountable rainbow — definitions
-- statement:
--   The first uncountable ordinal consists of all smaller ordinals under their usual order. Each unordered triple is represented by its strictly increasing enumeration.
-- source:
--   Jing Zhang, Some remarks on uncountable rainbow Ramsey theory, Question 5.5, https://arxiv.org/pdf/1809.00649#page=15

import Mathlib

namespace Prove2MeUncountableTripleRainbow

abbrev OmegaOne := Set.Iio (Cardinal.ord (Cardinal.aleph 1))

abbrev Triple := {p : OmegaOne × OmegaOne × OmegaOne // p.1 < p.2.1 ∧ p.2.1 < p.2.2}

end Prove2MeUncountableTripleRainbow


