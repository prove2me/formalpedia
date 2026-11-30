-- Prove2me | Definitions.hex_fd.hex_5f.Def_Formalism_LocalToGlobal_ProjectiveLattices_XPlusWireT
-- name    : Formalism_LocalToGlobal_ProjectiveLattices_XPlusWireT
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T11:28:34.465447+00:00
-- url     : https://prove2.me/theorems/fd5f50a2-21ac-5d58-b187-c92a9b6ed6de
-- title:
--   XPlus Wire T
-- statement:
--   Definitions and structural lemmas for XPlus Wire T, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/XPlusWireT.lean

import Definitions.hex_58.hex_cb.Def_Formalism_LocalToGlobal_ProjectiveLattices_IntegralExtensionOfRegR1
import Definitions.hex_a6.hex_03.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_WeightedPrimeSumBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.Pj
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps.EtaleWeightGaps NumberField IsDedekindDomain
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D}
def xplusProv (X : Prov D B P) (E : ∀ j h1 h2, PtExt (X j h1 h2))
    (hM : ∀ j h1 h2, IntAtExt (X j h1 h2) (E j h1 h2)) : Prov D B P :=
  fun j h1 h2 => xplus (X j h1 h2) (E j h1 h2) (hM j h1 h2)
section Up
variable {j : ℕ} (X : PJ D B P j) (E : PtExt X) (hM : IntAtExt X E) {ka wL wF : WeightFamilies.Wt D j}
variable {X} (G : GlobalFamilyData X ka wL wF)
end Up
section N
variable (N : ∀ j ka, (B.KO →+* ℂ) → B.Cusp j ka → ℝ)
    (n0 : ∀ j ka σ F, 0 ≤ N j ka σ F) (n1 : ∀ j ka σ F, N j ka σ F = 0 ↔ F = 0)
    (n2 : ∀ j ka σ (a : B.KO) F, N j ka σ (a • F) = ‖σ a‖ * N j ka σ F)
    (n3 : ∀ j ka σ F G, N j ka σ (F + G) ≤ N j ka σ F + N j ka σ G)
    (n4 : ∀ j ka σ F, N j ka σ F ≤ B.supN j ka σ F)
def xplusProvN (X : Prov D B P) (E : ∀ j h1 h2, PtExt (X j h1 h2))
    (hM : ∀ j h1 h2, IntAtExt (X j h1 h2) (E j h1 h2)) : Prov D (withNorm B N n0 n1 n2 n3 n4) P :=
  fun j h1 h2 => xplusN N n0 n1 n2 n3 n4 (X j h1 h2) (E j h1 h2) (hM j h1 h2)
section UpN
variable {j : ℕ} (X : PJ D B P j) (E : PtExt X) (hM : IntAtExt X E) {ka wL wF : WeightFamilies.Wt D j}
variable {X} (G : GlobalFamilyData X ka wL wF)
end UpN
end N
end Formalism.L2.Pj


