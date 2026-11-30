-- Prove2me | Definitions.hex_fb.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormalLiftSectionsNonvanishing
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormalLiftSectionsNonvanishing
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T04:49:49.252141+00:00
-- url     : https://prove2.me/theorems/fb2a7778-55f2-5b7b-af19-a925881ac283
-- title:
--   Formal Lift Sections Nonvanishing
-- statement:
--   Definitions and structural lemmas for Formal Lift Sections Nonvanishing, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FormalLiftSectionsNonvanishing.lean

import Mathlib
import Definitions.hex_2e.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubPairRight
import Definitions.hex_4f.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThickeningRestrictionCompatibleOpens
import Theorems.hex_35.hex_0c.Thm_GlobalTheory_CompanionTheory_FormalAlg_Lift_coord_secMulOn
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_1e.hex_5c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_inv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.CompanionTheory.FormalAlg.Lift.coord_secMulOn
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero


set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.AbLaw PositivityTheory.FormalThickening
open GlobalTheory.ProjSpace GlobalTheory.QCoh.Qcqs GlobalTheory.Cartier GlobalTheory.CompanionTheory.FormalAlg GlobalTheory.CompanionTheory.FormalAlg.Lift
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CompanionTheory.FormalAlg.Lift
variable {X : Scheme.{0}}
def nvl {M : LB X} {V : X.Opens} (s : SecOn M V) : X.Opens :=
  ⨆ i, X.basicOpen (GlobalTheory.LB.coord s i)
end GlobalTheory.CompanionTheory.FormalAlg.Lift
namespace GlobalTheory.CompanionTheory.FormalAlg.Lift
variable {X X' : Scheme.{0}}
end GlobalTheory.CompanionTheory.FormalAlg.Lift
namespace GlobalTheory.CompanionTheory.FormalAlg.Lift
section Tower
variable {R : Type} [CommRing R] (I : Ideal R)
  (Y : ∀ e : ℕ, Over (Spec (CommRingCat.of (R ⧸ I ^ (e + 1)))))
  (β : ∀ e, (Y e).left ⟶ (Y (e + 1)).left)
  (hβ : ∀ e, IsPullback (β e) (Y e).hom (Y (e + 1)).hom (thickTrans R I e))
end Tower
end GlobalTheory.CompanionTheory.FormalAlg.Lift
namespace GlobalTheory.CompanionTheory.FormalAlg.Lift
section Tower2
variable {R : Type} [CommRing R] (I : Ideal R)
  (Y : ∀ e : ℕ, Over (Spec (CommRingCat.of (R ⧸ I ^ (e + 1)))))
  (β : ∀ e, (Y e).left ⟶ (Y (e + 1)).left)
  (hβ : ∀ e, IsPullback (β e) (Y e).hom (Y (e + 1)).hom (thickTrans R I e))
  (N : ∀ e, LB (Y e).left) (v : ∀ e, LB.Iso (N e) ((N (e + 1)).pull (β e)))
  (hN : ∀ e, (N e).IsLB ∧ (v e).IsGen)
  {ι : Type} (D : ∀ e, Finset ι → (Y e).left.Opens)
end Tower2
end GlobalTheory.CompanionTheory.FormalAlg.Lift
namespace GlobalTheory.CompanionTheory.FormalAlg.Lift
end GlobalTheory.CompanionTheory.FormalAlg.Lift
namespace GlobalTheory.CompanionTheory.FormalAlg.Lift
section Core
variable {X : Scheme.{0}} {N : LB X}
abbrev ru {U W : X.Opens} (h : W ≤ U) : Γ(X, U)ˣ →* Γ(X, W)ˣ := Units.map (rs X h).toMonoidHom
abbrev cd {c : ℤ} {W : X.Opens} (x : SecOn (pw N c) W) (i : N.ι) : Γ(X, W ⊓ N.U i) :=
  GlobalTheory.LB.coord (L := pw N c) x i
variable {d : ℤ} {V : X.Opens}
def genU (τ : SecOn (pw N d) V) (y : SecOn (pw N (-d)) V)
    (hy : secMulOn rfl τ y = oneOn N (add_neg_cancel d) V) (i : N.ι) : Γ(X, V ⊓ N.U i)ˣ where
  val := GlobalTheory.LB.coord (L := pw N d) τ i
  inv := GlobalTheory.LB.coord (L := pw N (-d)) y i
  val_inv := congrArg (fun z => GlobalTheory.LB.coord (L := pw N (d + -d)) z i) hy
  inv_val := (mul_comm (G := Γ(X, V ⊓ N.U i)) _ _).trans
    (congrArg (fun z => GlobalTheory.LB.coord (L := pw N (d + -d)) z i) hy)
theorem genU_rel (τ : SecOn (pw N d) V) (y : SecOn (pw N (-d)) V)
    (hy : secMulOn rfl τ y = oneOn N (add_neg_cancel d) V) (i j : N.ι) {O : X.Opens}
    (hi : O ≤ V ⊓ N.U i) (hj : O ≤ V ⊓ N.U j) (hij : O ≤ N.U i ⊓ N.U j) :
    ru hi (genU τ y hy i) = (ru hij (N.g i j)) ^ d * ru hj (genU τ y hy j) := by
  apply Units.ext
  have e := GlobalTheory.LB.coord_rel (L := pw N d) τ i j hi hj hij
  rw [Units.val_mul, ← map_zpow]
  exact e
def genPow (τ : SecOn (pw N d) V) (y : SecOn (pw N (-d)) V)
    (hy : secMulOn rfl τ y = oneOn N (add_neg_cancel d) V) (n c : ℤ) (hc : c = d * n) :
    SecOn (pw N c) V :=
  GlobalTheory.LB.mkSec (L := pw N c) (fun i => ((genU τ y hy i ^ n : Γ(X, V ⊓ N.U i)ˣ) : Γ(X, V ⊓ N.U i)))
    (fun i j => by
      subst hc
      have hi : V ⊓ N.U i ⊓ N.U j ≤ V ⊓ N.U i := inf_le_left
      have hj : V ⊓ N.U i ⊓ N.U j ≤ V ⊓ N.U j := le_inf (inf_le_left.trans inf_le_left) inf_le_right
      have hij : V ⊓ N.U i ⊓ N.U j ≤ N.U i ⊓ N.U j :=
        le_inf (inf_le_left.trans inf_le_right) inf_le_right
      have e := congrArg (· ^ n) (genU_rel τ y hy i j hi hj hij)
      simp only [mul_zpow, ← zpow_mul, ← map_zpow] at e
      exact congrArg Units.val e)
end Core
end GlobalTheory.CompanionTheory.FormalAlg.Lift
namespace GlobalTheory.CompanionTheory.FormalAlg.Lift
section Core2
variable {X : Scheme.{0}} {N : LB X} {d : ℤ} {V : X.Opens}
instance subsingleton_bot : Subsingleton Γ(X, (⊥ : X.Opens)) :=
  ⟨fun a b => TopCat.Sheaf.eq_of_locally_eq' X.sheaf (fun e : Empty => e.elim) ⊥
    (fun e : Empty => e.elim) bot_le a b (fun e : Empty => e.elim)⟩
end Core2
end GlobalTheory.CompanionTheory.FormalAlg.Lift
namespace GlobalTheory.CompanionTheory.FormalAlg.Lift
section Core3
variable {X : Scheme.{0}} {N : LB X} {d : ℤ} {V : X.Opens}
end Core3
section Gr
variable {R : Type} [CommRing R] (I : Ideal R)
  (Y : ∀ e : ℕ, Over (Spec (CommRingCat.of (R ⧸ I ^ (e + 1)))))
  (N : ∀ e, LB (Y e).left) {ι : Type} (D : ∀ e, Finset ι → (Y e).left.Opens) (d : ℤ)
end Gr
end GlobalTheory.CompanionTheory.FormalAlg.Lift
namespace GlobalTheory.CompanionTheory.FormalAlg.Lift
end GlobalTheory.CompanionTheory.FormalAlg.Lift


