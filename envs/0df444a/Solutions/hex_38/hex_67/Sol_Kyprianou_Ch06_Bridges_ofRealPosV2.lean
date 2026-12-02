-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.ofRealPosV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T09:16:43.007998+00:00
-- url     : https://prove2.me/submissions/61706eb6-06fc-41a9-856b-b3f0aee679bd

import Mathlib
theorem solution (q : Real) (hq : 0 < q) : 0 < ENNReal.ofReal q := ENNReal.ofReal_pos.mpr hq
