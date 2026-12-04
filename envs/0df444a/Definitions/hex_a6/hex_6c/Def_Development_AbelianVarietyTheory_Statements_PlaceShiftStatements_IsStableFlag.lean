-- Prove2me | Definitions.hex_a6.hex_6c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_IsStableFlag
-- name    : Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_IsStableFlag
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T00:34:51.474676+00:00
-- url     : https://prove2.me/theorems/a66c1027-7d01-5cd8-9bbb-8d16a417e667
-- title:
--   Is Stable Flag
-- statement:
--   Definitions and structural lemmas for Is Stable Flag, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Statements/PlaceShiftStatements/IsStableFlag.lean

import Mathlib
import Definitions.hex_b3.hex_69.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_ChainOfKernelsUnique
import Theorems.hex_31.hex_97.Thm_GlobalTheory_AmpleLocal_Gen_mono
import Theorems.hex_5b.hex_81.Thm_GlobalTheory_AmpleLocal_Pack_mono
import Theorems.hex_5b.hex_11.Thm_GlobalTheory_AmpleLocal_Sc_mono
import Theorems.hex_71.hex_c3.Thm_GlobalTheory_ThetaModelGroup_RegOn_mono
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono
import Theorems.hex_be.hex_bf.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_mono
import Theorems.hex_f5.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_mono

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (RingAct)
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.IwLevel
structure IsStableFlag {T : Scheme.{0}} {O : Type} [Ring O] {A : Over T} [GrpObj A] (ρ : RingAct A O) {n : ℕ}
    (r : Fin (n + 1) → ℕ) (K : Fin (n + 1) → Over T) (_ : ∀ j, GrpObj (K j)) (i : ∀ j, K j ⟶ A) : Prop where
  hom : ∀ j, IsMonHom (i j)
  mono : ∀ j, Mono (i j)
  rank : ∀ j, IsIsogDeg (toUnit (K j)) (r j)
  stable : ∀ j, IsStable ρ (i j)
  incr : ∀ (j : Fin n) (T' : Over T) (x : T' ⟶ A), InSub (i j.castSucc) x → InSub (i j.succ) x
def FlagSubRep : Prop :=
  ∀ (S : Scheme.{0}) [IsLocallyNoetherian S] (O : Type) [Ring O] (G : Over S) [GrpObj G] [IsCommMonObj G]
    (ρ : RingAct G O) (n : ℕ) (r : Fin (n + 1) → ℕ), IsFinite G.hom → Flat G.hom →
    ∃ (Y : Scheme.{0}) (g : Y ⟶ S) (K : Fin (n + 1) → Over Y) (hK : ∀ j, GrpObj (K j))
      (i : ∀ j, K j ⟶ (Over.pullback g).obj G), IsProper g ∧ IsStableFlag (actPull ρ g) r K hK i ∧
      ∀ (T : Scheme.{0}) (t : T ⟶ S) (K' : Fin (n + 1) → Over T) (hK' : ∀ j, GrpObj (K' j))
        (i' : ∀ j, K' j ⟶ (Over.pullback t).obj G), IsStableFlag (actPull ρ t) r K' hK' i' →
        ∃! f : T ⟶ Y, f ≫ g = t ∧ ∃ u : ((Over.pullback t).obj G).left ⟶ ((Over.pullback g).obj G).left,
          u ≫ pullback.fst G.hom g = pullback.fst G.hom t ∧ u ≫ pullback.snd G.hom g = pullback.snd G.hom t ≫ f ∧
          ∀ j, ∃ v : (K' j).left ⟶ (K j).left, IsPullback (i' j).left v u (i j).left
end GlobalTheory.IwLevel
end


