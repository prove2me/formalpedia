-- Prove2me | Definitions.hex_a3.hex_8e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_GeoDefs
-- name    : Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_GeoDefs
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T20:24:30.38839+00:00
-- url     : https://prove2.me/theorems/a38ee5c4-e572-4b8d-8016-af667e0e468c
-- title:
--   Geo Defs
-- statement:
--   Definitions and structural lemmas for Geo Defs, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/ConeSectionRestriction/GeoDefs.lean

import Mathlib
import Definitions.hex_30.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsCompletedStrictHens
import Definitions.hex_d4.hex_86.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_SEqOne
import Definitions.hex_30.hex_f7.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_SeamDefs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Geo.Tor
namespace CrystallineSemistableComparison.Pb
attribute [local instance] MvPolynomial.gradedAlgebra
abbrev grK (K : Type) [Field K] (N : ℕ) := MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K
theorem xv_mem (K : Type) [Field K] (N : ℕ) (j : Fin (N + 1)) : (MvPolynomial.X j : MvPolynomial (Fin (N + 1)) K) ∈ grK K N 1 :=
  MvPolynomial.isHomogeneous_X K j
def evV {K : Type} [Field K] {X : Scheme.{0}} {N : ℕ} (i : X ⟶ PSpace K N) (g : MvPolynomial (Fin (N + 1)) K)
    (V : X.Opens) (h : V ≤ i ⁻¹ᵁ Proj.basicOpen (grK K N) g) : HomogeneousLocalization.Away (grK K N) g →+* Γ(X, V) :=
  (i.appLE _ V h).hom.comp (Proj.awayToSection (grK K N) g).hom
def homIdeal {K : Type} [Field K] {X : Scheme.{0}} {N : ℕ} (i : X ⟶ PSpace K N) : Ideal (MvPolynomial (Fin (N + 1)) K) :=
  Ideal.span {f | ∃ (d : ℕ) (hf : f ∈ grK K N (d • 1)), ∀ j : Fin (N + 1),
    evV i (MvPolynomial.X j) (i ⁻¹ᵁ Proj.basicOpen (grK K N) (MvPolynomial.X j)) le_rfl
      (HomogeneousLocalization.Away.mk (grK K N) (xv_mem K N j) d f hf) = 0}
def yS {K : Type} [Field K] {N m : ℕ} (y : Fin m → MvPolynomial (Fin (N + 1)) K) (S : Finset (Fin m)) :
    MvPolynomial (Fin (N + 1)) K :=
  ∏ k ∈ S, y k
def yRatio {K : Type} [Field K] {N e d : ℕ} (y : Fin (d + 1) → MvPolynomial (Fin (N + 1)) K)
    (hy : ∀ k, (y k).IsHomogeneous e) (k : Fin d) : Γ(PSpace K N, Proj.basicOpen _ (y 0)) :=
  (Proj.awayToSection _ (y 0)).hom
    (HomogeneousLocalization.Away.mk _ ((MvPolynomial.mem_homogeneousSubmodule e (y 0)).2 (hy 0)) 1 (y k.succ)
      (by simpa using (MvPolynomial.mem_homogeneousSubmodule e (y k.succ)).2 (hy k.succ)))
def tV {K : Type} [Field K] {X : Scheme.{0}} {N e d : ℕ} (i : X ⟶ PSpace K N)
    (y : Fin (d + 1) → MvPolynomial (Fin (N + 1)) K) (hy : ∀ k, (y k).IsHomogeneous e) (V : X.Opens)
    (hV : V ≤ ⨅ k, i ⁻¹ᵁ Proj.basicOpen (grK K N) (y k)) (k : Fin d) : Γ(X, V) :=
  (i.appLE _ V (hV.trans (iInf_le (fun k => i ⁻¹ᵁ Proj.basicOpen (grK K N) (y k)) 0))).hom (yRatio y hy k)
abbrev resO {X : Scheme.{0}} {V W : X.Opens} (h : V ≤ W) : Γ(X, W) →+* Γ(X, V) := (X.presheaf.map (homOfLE h).op).hom
end CrystallineSemistableComparison.Pb


