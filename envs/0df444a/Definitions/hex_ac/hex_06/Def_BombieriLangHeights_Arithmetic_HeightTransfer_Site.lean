-- Prove2me | Definitions.hex_ac.hex_06.Def_BombieriLangHeights_Arithmetic_HeightTransfer_Site
-- name    : BombieriLangHeights_Arithmetic_HeightTransfer_Site
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:36:47.874921+00:00
-- url     : https://prove2.me/theorems/ac06220a-9f01-5f8e-9e9a-844f5bdffa43
-- title:
--   Site for height transfer
-- statement:
--   A structure packaging a characteristic zero field with a coordinate tuple of length $M+1$, a transcendence basis, a dual derivation basis, and normalisation conditions.
-- source:
--   alpo.ge/statements_only, BombieriLangHeights.lean:176

import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace BombieriLangHeights
noncomputable section
namespace Arithmetic.HeightTransfer
open MvPolynomial NumberField Module Height IsDedekindDomain

structure Site (M : ℕ) : Type 1 where
  K : Type
  [field : Field K]
  [charZero : CharZero K]
  n : ℕ
  x : Fin (M + 1) → K
  T : Fin n → Fin (M + 1)
  D : Basis (Fin n) K (Derivation ℚ K K)
  one : x 0 = 1
  top : IntermediateField.adjoin ℚ (Set.range x) = ⊤
  basis : IsTranscendenceBasis ℚ (x ∘ T)
  dual : ∀ i j, D i (x (T j)) = if i = j then 1 else 0
attribute [instance] _root_.BombieriLangHeights.Arithmetic.HeightTransfer.Site.field _root_.BombieriLangHeights.Arithmetic.HeightTransfer.Site.charZero


