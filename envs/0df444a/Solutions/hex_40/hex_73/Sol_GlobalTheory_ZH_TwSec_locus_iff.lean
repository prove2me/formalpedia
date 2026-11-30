-- Prove2me | solution 1 for GlobalTheory.ZH.TwSec.locus_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T13:40:40.252803+00:00
-- url     : https://prove2.me/submissions/6876be76-9ebd-496b-adf3-22a78caca03f

import Mathlib
import Definitions.hex_23.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_PullChartIsLB
import Definitions.hex_d2.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsPartPartSec
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_59.hex_0e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_PrecompleteBases_PsbLb
import Definitions.hex_fc.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PureWeightSectionToTwistedPolarisationPower
import Theorems.hex_24.hex_74.Thm_GlobalTheory_ZH_TwSec_mem_locus_iff
import Theorems.hex_46.hex_d3.Thm_GlobalTheory_ZH_TwSec_mem_locus_term
import Theorems.hex_36.hex_f9.Thm_GlobalTheory_ZH_TwSec_base_ext
import Theorems.hex_83.hex_cd.Thm_P2M_GlobalTheory_ZH_TwSec___mem_307c8fbf3b1a
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_7e.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_linComb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
attribute [local instance] SplitExt.free SplitExt.finite MvPolynomial.gradedAlgebra
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.TwSec
variable {k : Type} [Field k] (Φ : FibPre k) (d : ℕ) (α : Φ.E.X)
variable {Φ d α}
variable {N : ℕ} (π : Φ.Pol N) (α)
variable (d)
variable {α d}
namespace GlobalTheory.ZH.TwSec
theorem _root_.solution {φ : (Φ.H d).Sec} {w : ∀ l, Γ(Φ.E.B.left, Φ.N₀.U l)} (h : ∀ l : Φ.N₀.ι, φ.f l = term Φ d α l (w l))
    (s : LB.Sec (Out.twistLB π.PB.A π.PB.L (N * d) (π.c α)))
    (H : ∀ y j l, y ∈ (tw d α π).U j → y ∈ Φ.N₀.U l →
      (IsUnit (gs (ρ π).left y _ (s.f j)) ↔ IsUnit (gs (𝟙 _) y _ (w l)))) (x : Φ.Pt) :
    ⊤ ≤ x.left ⁻¹ᵁ Out.nonzeroLocus φ ↔
      ⊤ ≤ (Out.ptSecT π.PB.A (x ≫ Φ.D.q ≫ π.β.hom)).left ⁻¹ᵁ Out.nonzeroLocus s := by
  have e : Out.ptSecT π.PB.A (x ≫ Φ.D.q ≫ π.β.hom) = x ≫ Φ.D.q ≫ ρ π :=
    CartesianMonoidalCategory.hom_ext _ _ (base_ext _ _) (by simp [ρ, Out.ptSecT])
  have key : ∀ z : Φ.G.left, z ∈ Out.nonzeroLocus φ ↔ (ρ π).left (Φ.D.q.left z) ∈ Out.nonzeroLocus s := fun z => by
    obtain ⟨l, hl⟩ := exists_chart Φ.isLB (Φ.D.q.left z)
    obtain ⟨j, hj⟩ := exists_chart (L := tw d α π) (LB.isLB_linComb π.PB.isLB _ _) (Φ.D.q.left z)
    rw [mem_locus_term h z l hl, ← H _ j l hj hl, mem_locus_iff s _ _ (ρ_mem π _ j _ hj)]
  rw [e]
  exact forall₂_congr fun p _ => key (x.left p)
end GlobalTheory.ZH.TwSec
