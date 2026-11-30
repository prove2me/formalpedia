-- Prove2me | solution 1 for GlobalTheory.ZH.TwSec.pure_sec_twist
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T17:13:14.465781+00:00
-- url     : https://prove2.me/submissions/ef23a79c-c328-426e-a688-b06ab770e0cf

import Mathlib
import Definitions.hex_23.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_PullChartIsLB
import Definitions.hex_d2.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsPartPartSec
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_59.hex_0e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_PrecompleteBases_PsbLb
import Definitions.hex_fc.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PureWeightSectionToTwistedPolarisationPower
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_10.hex_32.Thm_GlobalTheory_ZH_TwSec_Cob_congr
import Theorems.hex_c5.hex_4e.Thm_GlobalTheory_ZH_TwSec_Fam_move
import Theorems.hex_d9.hex_b3.Thm_GlobalTheory_ZH_TwSec_gs_sec
import Theorems.hex_75.hex_d4.Thm_GlobalTheory_ZH_TwSec_exists_pull
import Theorems.hex_e1.hex_83.Thm_GlobalTheory_ZH_TwSec_cPoint_self
import Theorems.hex_b7.hex_c6.Thm_GlobalTheory_ZH_TwSec_eq_term
import Theorems.hex_ed.hex_11.Thm_GlobalTheory_ZH_TwSec_fam_of_term
import Theorems.hex_38.hex_74.Thm_GlobalTheory_ZH_TwSec_exists_term
import Theorems.hex_76.hex_fd.Thm_GlobalTheory_ZH_TwSec_cob_tw
import Theorems.hex_56.hex_f2.Thm_P2M_GlobalTheory_ZH_TwSec___eq_b4188f5c84f4
import Theorems.hex_18.hex_b1.Thm_P2M_GlobalTheory_ZH_TwSec___inv_02e5e2653f65
import Theorems.hex_2b.hex_a9.Thm_P2M_GlobalTheory_ZH_TwSec_inv___3831bb6fcd10
import Theorems.hex_83.hex_cd.Thm_P2M_GlobalTheory_ZH_TwSec___mem_307c8fbf3b1a
import Theorems.hex_40.hex_73.Thm_GlobalTheory_ZH_TwSec_locus_iff
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_a3.hex_86.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_self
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
namespace GlobalTheory.ZH.TwSec
theorem _root_.solution : (∀ (k : Type) [Field k] [IsAlgClosed k] (Φ : FibPre k) (N d : ℕ) (π : Φ.Pol N) (α : Φ.E.X), 1 ≤ N → 1 ≤ d → (∀ φ : (Φ.H d).Sec, Φ.Pure α φ → ∃ s : LB.Sec (Out.twistLB π.PB.A π.PB.L (N * d) (π.c α)), ((∀ j, s.f j = 0) → ∀ l, φ.f l = 0) ∧ ∀ x : Φ.Pt, (⊤ ≤ x.left ⁻¹ᵁ Out.nonzeroLocus φ ↔ ⊤ ≤ (Out.ptSecT π.PB.A (x ≫ Φ.D.q ≫ π.β.hom)).left ⁻¹ᵁ Out.nonzeroLocus s)) ∧ ∀ s : LB.Sec (Out.twistLB π.PB.A π.PB.L (N * d) (π.c α)), ∃ φ : (Φ.H d).Sec, Φ.Pure α φ ∧ ∀ x : Φ.Pt, (⊤ ≤ x.left ⁻¹ᵁ Out.nonzeroLocus φ ↔ ⊤ ≤ (Out.ptSecT π.PB.A (x ≫ Φ.D.q ≫ π.β.hom)).left ⁻¹ᵁ Out.nonzeroLocus s)) := by
  intro k _ _ Φ N d π α _ _
  have hT : (tw d α π).IsLB := LB.isLB_linComb π.PB.isLB _ _
  refine ⟨fun φ hφ => ?_, fun s => ?_⟩
  · obtain ⟨b, hb, hu⟩ := (fam_of_term (eq_term hφ)).move (W' := (tw d α π).U) (c' := tr (tw d α π) (𝟙 _)) (exists_chart Φ.isLB)
      (fun y j hy => gm_self hT (𝟙 _) y hy) (cob_tw d α π)
    obtain ⟨s, hs⟩ := exists_pull π.PB.L (ψ α π)
      ![(snd (Out.baseOver (Sp k)) π.PB.A).left, (Out.translPt π.PB.A (π.c α)).left] ![((N * d : ℕ) : ℤ) - 1, 1]
      (snd (Out.baseOver (Sp k)) π.PB.A ≫ π.β.inv).left
      (fun i => by rw [ψ_eq, ← Category.assoc, inv_ρ, Category.id_comp]) (Fam.sec (L := tw d α π) hb)
    have hv : ∀ y j, y ∈ (tw d α π).U j → gs (ρ π).left y ((Out.twistLB π.PB.A π.PB.L (N * d) (π.c α)).U j) (s.f j) =
        gs (𝟙 _) y ((tw d α π).U j) (b j) := fun y j hj =>
      (hs _ (ρ π).left y j (ρ_mem π (N * d) j y hj)).trans (by rw [ρ_inv]; rfl)
    refine ⟨s, fun h0 l => ?_, locus_iff π (eq_term hφ) s fun y j l hj hl => ?_⟩
    · have hw : Φ.wt φ α l = 0 := fn_ext fun y hy => by
        obtain ⟨j, hj⟩ := exists_chart hT y
        obtain ⟨u, e⟩ := hu y j l hj hy
        have e₀ : gs (𝟙 _) y ((tw d α π).U j) (b j) = 0 :=
          (hv y j hj).symm.trans ((congrArg (gs (ρ π).left y _) (h0 j)).trans
            ((gs_eq _ y _ (ρ_mem π (N * d) j y hj) _).trans (by rw [map_zero, map_zero])))
        rw [(Units.mul_right_eq_zero u).1 (e.symm.trans e₀), gs_eq (𝟙 _) y _ hy, map_zero, map_zero]
      refine (eq_term hφ l).trans ?_
      rw [hw]
      exact (congrArg (· * _) (map_zero (Φ.D.q.left.app (Φ.N₀.U l)).hom)).trans (zero_mul _)
    · obtain ⟨u, e⟩ := hu y j l hj hl
      rw [(hv y j hj).trans e, Units.isUnit_units_mul]
  · obtain ⟨s', hs⟩ := exists_pull π.PB.L _ (ψ α π) _ (ρ π).left (ψ_eq π) s
    obtain ⟨w, hw, hu⟩ := Fam.move (W := (tw d α π).U) (c := tr (tw d α π) (𝟙 _)) (a := s'.f)
      (fun y i j hi hj => gs_sec s' (𝟙 _) y hi hj) (exists_chart hT) (cPoint_self Φ d α)
      (((cob_tw d α π).refine Prod.swap fun p => (inf_comm _ _).le).inv.congr fun y p q _ _ => by
        rw [mul_inv_rev, inv_inv]; rfl)
    obtain ⟨φ, hφ, e⟩ := exists_term hw
    refine ⟨φ, hφ, locus_iff π e s fun y j l hj hl => ?_⟩
    obtain ⟨u, e'⟩ := hu y l j hl hj
    have e₁ := hs _ (𝟙 _) y j hj
    rw [Category.id_comp] at e₁
    rw [e', Units.isUnit_units_mul]
    exact (congrArg IsUnit e₁).symm.to_iff
end GlobalTheory.ZH.TwSec
