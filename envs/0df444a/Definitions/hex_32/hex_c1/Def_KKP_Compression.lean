-- Prove2me | Definitions.hex_32.hex_c1.Def_KKP_Compression
-- name    : KKP_Compression
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T11:57:47.597662+00:00
-- url     : https://prove2.me/theorems/32c1de28-b855-54bd-aafb-5300dd373bfa
-- title:
--   Compression
-- statement:
--   Definitions and structural lemmas for Compression, from Idris Ali Shaik; reuses five Apache-2.0 BN spectral modules by Shengtong Zhang (shaikidris/kkp-connected-spectral-counterexamples; see pinned LICENSE and formalization.yaml)'s pinned Connected counterexamples to the exact color-critical two-eigenvalue spectral bound development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/shaikidris/kkp-connected-spectral-counterexamples/blob/c611a4a733fe796809cd941f96ff8f2c294fd1ef/KKP/Compression.lean

module
public import Definitions.hex_b8.hex_d1.Def_KKPSpectral_BN_Spectral_Variational
public import Definitions.hex_f3.hex_b7.Def_KKPSpectral_BN_Spectral_Interlace
set_option autoImplicit true
@[expose] public section
@[expose] public section
namespace KKP
open Matrix
variable {n : Type*} [Fintype n] [DecidableEq n]
end KKP


