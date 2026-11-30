-- Prove2me | Definitions.hex_ce.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HypCLatticeConsequences
-- name    : Development_AbelianVarietyTheory_Proofs_HeightProofs_HypCLatticeConsequences
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T15:10:14.583447+00:00
-- url     : https://prove2.me/theorems/ceb586a7-36c2-5a3f-ace4-30b382054d5c
-- title:
--   Hyp CLattice Consequences
-- statement:
--   Definitions and structural lemmas for Hyp CLattice Consequences, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/HypCLatticeConsequences.lean

import Mathlib
import Definitions.hex_17.hex_ec.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_TheoremZeroOfReducedInputs
import Definitions.hex_f5.hex_06.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_InnerEuclideanEmbeddingEqAverage
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.MainNotions.Gaps.NetNorms Formalism.L2.Pj
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace GlobalTheory.NetWire
def NormLaws {D : D7} (B : WeightFamilies.Prov D) (N : ∀ j ka, (B.KO →+* ℂ) → B.Cusp j ka → ℝ) : Prop :=
  (∀ j ka σ F, 0 ≤ N j ka σ F) ∧ (∀ j ka σ F, N j ka σ F = 0 ↔ F = 0) ∧
  (∀ j ka σ (a : B.KO) F, N j ka σ (a • F) = ‖σ a‖ * N j ka σ F) ∧
  (∀ j ka σ F G, N j ka σ (F + G) ≤ N j ka σ F + N j ka σ G) ∧
  (∀ j ka σ F, N j ka σ F ≤ B.supN j ka σ F)
section Defs
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} {N : ∀ j ka, (B.KO →+* ℂ) → B.Cusp j ka → ℝ} (n : NormLaws B N)
abbrev base : WeightFamilies.Prov D := withNorm B N n.1 n.2.1 n.2.2.1 n.2.2.2.1 n.2.2.2.2
def pj (X : PJ D B P j) : PJ D (base n) P j := PJ.tol2NormAlt N n.1 n.2.1 n.2.2.1 n.2.2.2.1 n.2.2.2.2 X
def sc (S : Scal B) : Scal (base n) := scalarsWithNorm N n.1 n.2.1 n.2.2.1 n.2.2.2.1 n.2.2.2.2 S
def gd {X : PJ D B P j} {ka wL wF : WeightFamilies.Wt D j} (G : GlobalFamilyData X ka wL wF) : GlobalFamilyData (pj n X) ka wL wF :=
  ⟨G.N, G.w, G.del, G.th', G.rz, G.alz, G.th0, G.zc, G.rq, G.th, G.iet, G.et, G.mx⟩
end Defs
section Wrappers
def FinalTheorems (α : Sort 1) : Sort 1 := α
def Tgt (α : Sort 1) : Sort 1 := α
def SrcP (p : Prop) : Prop := p
def TgtP (p : Prop) : Prop := p
def move {α β : Type} (f : FinalTheorems α → Tgt β) : α → β := f
end Wrappers
local unif_hint (α β : Type) where
  ⊢ FinalTheorems α =?= Tgt β
local unif_hint (p q : Prop) where
  ⊢ SrcP p =?= TgtP q
attribute [local irreducible] FinalTheorems Tgt SrcP TgtP
def pd {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} {N : ∀ j ka, (B.KO →+* ℂ) → B.Cusp j ka → ℝ} (n : NormLaws B N) {X : PJ D B P j} {ka wL wF : WeightFamilies.Wt D j} {G : GlobalFamilyData X ka wL wF} {la : HeightOneSpectrum (𝓞 B.KO)} (Q : LocalPointData G la) : LocalPointData (gd n G) la :=
  ⟨fun ζ => Q.y (move (α := PtsG (gd n G) la) (β := PtsG G la) (fun x => x) ζ), Q.g0,
   fun ζ => Q.c (move (α := PtsG (gd n G) la) (β := PtsG G la) (fun x => x) ζ)⟩
end GlobalTheory.NetWire


