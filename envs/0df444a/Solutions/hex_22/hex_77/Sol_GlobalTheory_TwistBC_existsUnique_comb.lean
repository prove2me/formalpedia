-- Prove2me | solution 1 for GlobalTheory.TwistBC.existsUnique_comb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T12:25:02.65067+00:00
-- url     : https://prove2.me/submissions/f8ddce8a-fd07-43aa-889d-95c110ce5bab

import Mathlib
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_ff.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocalC
import Definitions.hex_10.hex_4f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBPull
import Definitions.hex_60.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SecBaseChangeOfPerf
import Definitions.hex_32.hex_15.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SectionsPowerTwistBasisStableBaseChange
import Theorems.hex_7f.hex_df.Thm_GlobalTheory_TwistBC_exists_comb
import Theorems.hex_59.hex_60.Thm_GlobalTheory_AbLaw_SecBC_Rep_sec_eq
import Theorems.hex_bd.hex_06.Thm_GlobalTheory_AbLaw_SecBC_Rep_sum
import Theorems.hex_5f.hex_23.Thm_GlobalTheory_AbLaw_SecBC_rep_main
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_ef.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_gen
import Theorems.hex_f5.hex_a7.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_sec
import Theorems.hex_d9.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gen_chartPull
import Theorems.hex_1c.hex_d0.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_div
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
import Theorems.hex_6f.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sval_pullMulSec
import Theorems.hex_1e.hex_5c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_inv
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.AbLaw
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (gs gm gs_eq gs_res gs_pull gs_mul gs_unit fn_ext sec_trans ChartPull chartPullSame
  gm_pull_g gm_linComb gm_div mem_pull LBIso Good val sval FormEq exists_sec exists_gen pullMulSec sval_pullMulSec
  val_pull val_inv exists_chart trF gen_chartPull chartPullId)
open GlobalTheory.AbLaw.SecBC
noncomputable section
open GlobalTheory GlobalTheory.TwistBC
variable {X X' Y : Scheme.{0}} {L : LB Y} {K : Type} [Fintype K] {φ : K → (X ⟶ Y)} {ε : K → ℤ} {R : Type} [CommRing R]
  {f : X ⟶ Spec (CommRingCat.of R)} {F : Perf f (LB.LinComb L φ ε)}
namespace GlobalTheory.TwistBC
theorem _root_.solution {R' : Type} [CommRing R'] (g : R →+* R') {π : X' ⟶ X}
    {f' : X' ⟶ Spec (CommRingCat.of R')} (H : IsPullback π f' f (Spec.map (CommRingCat.ofHom g)))
    {ψ : K → (X' ⟶ Y)} (e : ∀ k, ψ k = π ≫ φ k) {m : ℕ} (B : Matrix (Fin F.a) (Fin m) R) (hB : F.D₀ * B = 0)
    (hu : ∀ v : Fin F.a → R', (F.D₀.map g).mulVec v = 0 → ∃! z : Fin m → R', (B.map g).mulVec z = v)
    (b : Fin m → LB.Sec (LB.LinComb L ψ ε)) (hb : ∀ i, Rep π ψ F (cstTop f') (fun k => g (B k i)) (b i).f)
    (s : LB.Sec (LB.LinComb L ψ ε)) : ∃! z : Fin m → R', Comb s (fun i => cstTop f' (z i)) b := by
  obtain ⟨-, h₂, h₃⟩ := rep_main (F := F) e g f' H (cstTop f') fun _ => rfl
  have ker : ∀ z, (F.D₀.map g).mulVec ((B.map g).mulVec z) = 0 := fun z => by
    rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, hB, Matrix.map_zero _ (map_zero _), Matrix.zero_mulVec]
  have rep : ∀ (z : Fin m → R') (s : LB.Sec (LB.LinComb L ψ ε)), Comb s (fun i => cstTop f' (z i)) b →
      Rep π ψ F (cstTop f') ((B.map g).mulVec z) s.f := fun z s hs => by
    have := Rep.sum e hb z
    rw [show s.f = _ from funext hs]
    exact this
  obtain ⟨v, hv, hr⟩ := h₂ s
  obtain ⟨z, rfl, hz⟩ := hu v hv
  refine ⟨z, ?_, fun z' hz' => hz z' (h₃ _ _ s (ker z') hv (rep z' s hz') hr)⟩
  obtain ⟨s₁, hs₁⟩ := exists_comb (fun i => cstTop f' (z i)) b
  rw [Rep.sec_eq e hr (rep z s₁ hs₁)]
  exact hs₁
end GlobalTheory.TwistBC
