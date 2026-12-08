-- Prove2me | Definitions.hex_10.hex_8b.Def_FueterPolyaConjecture_Arithmetic_Roth_Subspace_kappa13
-- name    : FueterPolyaConjecture_Arithmetic_Roth_Subspace_kappa13
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:48:51.635939+00:00
-- url     : https://prove2.me/theorems/108b3973-daa5-54da-a592-1eab8e30ceab
-- title:
--   Helper constant $\kappa_{13}$
-- statement:
--   A natural number function of $N,q,d,t$ built from $\kappa_{10}$, $\kappa_9$ and $\kappa_8$.
-- source:
--   alpo.ge/statements_only, FueterPolyaConjecture.lean:129

import Mathlib
import Definitions.hex_9f.hex_05.Def_FueterPolyaConjecture_Arithmetic_Roth_Subspace_kappa10

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
namespace FueterPolyaConjecture
namespace Arithmetic.Roth.Subspace

def kappa13 (N q d t : ℕ) : ℕ := d * ((kappa10 N q t + 1) * N * (kappa9 N q t + kappa8 N q) + 1)


