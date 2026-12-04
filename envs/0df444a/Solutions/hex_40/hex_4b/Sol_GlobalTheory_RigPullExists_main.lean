-- Prove2me | solution 1 for GlobalTheory.RigPullExists.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T11:27:18.009073+00:00
-- url     : https://prove2.me/submissions/301b9318-54b8-4283-82e2-24117ac55d29

import Mathlib
import Definitions.hex_be.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HasFinOrderIff
import Definitions.hex_14.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_HasGenPull
import Definitions.hex_65.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SpanEqTopOfFunctionals
import Definitions.hex_48.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniqueThetaConst
import Definitions.hex_80.hex_62.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsSectionNormMultiple
import Theorems.hex_37.hex_e7.Thm_GlobalTheory_RigPullExists_exists_isRigPull
import Theorems.hex_74.hex_25.Thm_GlobalTheory_PullGenG_hasGen_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.QForm IsLocalRing
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.GeneratorsCompare
open GlobalTheory GlobalTheory.RigPullExists
namespace GlobalTheory.RigPullExists
theorem _root_.solution : ∀ (V : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (t : SAB H (Sp V)) (P : PELUnif (maximalIdeal V) t) (F : Type) [Field F] [Algebra (FractionRing V) F], letI := H.starRing; ∀ (a : 𝓞 E) (N : ℕ), a * star a = (N : 𝓞 E) → 0 < N → ∀ (k : ℕ) (σ : LB.Sec (LPow t.G P.U.LG.L (k : ℤ) (TF (R := V) F))), ∃ σ₁ : LB.Sec (LPow t.G P.U.LG.L ((k * N : ℕ) : ℤ) (TF (R := V) F)), RigidNormaliserGenerators.IsRigPull t.G P.U.LG (t.act.act a) (k : ℤ) ((k * N : ℕ) : ℤ) σ σ₁ := by
  intro V _ _ _ E _ _ _ H t P F _ _ a N hN _ k σ
  letI := H.starRing
  haveI := t.act.hom a
  refine exists_isRigPull P.U.LG (t.act.act a) _ _ ?_ σ
  rw [P.bundle]
  exact PullGenG.hasGen_pull t.PP t.cub t.act.toRingAct H.w0 a N hN (t.adj a) t.prim k
end GlobalTheory.RigPullExists
