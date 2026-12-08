-- Prove2me | Definitions.hex_ec.hex_51.Def_Common_PureShimura_LieLattice
-- name    : Common_PureShimura_LieLattice
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:40:16.494216+00:00
-- url     : https://prove2.me/theorems/ec512c16-863a-5136-8005-c4c75f92d4e0
-- title:
--   Integral Lie lattice
-- statement:
--   A structure with integer structure constants on $n$ basis elements that are alternating in the appropriate index sense and satisfy a Jacobi identity.
-- source:
--   alpo.ge/statements_only, ZilberPinkConjecture.lean:15 (identical copy shared by ZilberPinkConjecture.lean, ZilberPinkHeights.lean)

import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace Common
namespace PureShimura
open Matrix Complex

structure LieLattice (n : ℕ) where
  c : Fin n → Matrix (Fin n) (Fin n) ℤ
  alt : ∀ i j k, c i k j = - c j k i
  jac : ∀ i j, c i * c j - c j * c i = ∑ k, c i k j • c k


