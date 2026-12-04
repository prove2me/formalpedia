-- Prove2me | Definitions.hex_72.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SetAutSelfNaut
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SetAutSelfNaut
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T00:00:13.581407+00:00
-- url     : https://prove2.me/theorems/72a53b7d-0ee0-5d10-a7a4-a2df1d7a28b0
-- title:
--   Set Aut Self Naut
-- statement:
--   Definitions and structural lemmas for Set Aut Self Naut, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SetAutSelfNaut.lean

import Mathlib
import Definitions.hex_d8.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlocksUnique
import Definitions.hex_b2.hex_56.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SpecialNotMono0
import Definitions.hex_58.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DepthZeroLabelsOfLabelLaws
import Definitions.hex_db.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_Mono0OfLpDimEqOne
import Definitions.hex_27.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsEquivOfMapEq
import Theorems.hex_84.hex_7b.Thm_GlobalTheory_WeilDeligne_WD_lpUnr_spec
import Theorems.hex_b5.hex_9b.Thm_GlobalTheory_WeilDeligne_WD_tame_of_unr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.HeightCounting
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host NumberField IsDedekindDomain Polynomial
open GlobalTheory.WeilDeligne
def CGK.of {R : Ranks} {H : Host R} {what₂ : Rows.Data R} {N : NData R H what₂} (A : NAut N) : CGK A :=
  CGK.ofSide A
def RowWD.unram (D : D7) (m : D.what₂.FT → PlE D.host → Multiset ℂ) (h0 : ∀ σ w, (0:ℂ) ∉ m σ w)
    (hc : ∀ σ w, Multiset.card (m σ w) = D.R.r) : RowWD D where
  par σ w := WD.lpUnr _ (m σ w)
  sat := m
  dim σ w := (WD.lpUnr_spec (m σ w) (h0 σ w)).2.2.trans (hc σ w)
  tame σ _ _ := WD.tame_of_unr (WD.lpUnr_spec (m σ _) (h0 σ _)).1
end GlobalTheory.HeightCounting
end


