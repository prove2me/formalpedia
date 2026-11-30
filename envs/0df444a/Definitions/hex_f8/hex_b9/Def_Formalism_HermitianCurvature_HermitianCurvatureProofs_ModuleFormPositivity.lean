-- Prove2me | Definitions.hex_f8.hex_b9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModuleFormPositivity
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_ModuleFormPositivity
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T09:54:59.890051+00:00
-- url     : https://prove2.me/theorems/f8b9b5f2-7a0e-44e2-b71a-e34122068216
-- title:
--   Module Form Positivity
-- statement:
--   Definitions and structural lemmas for Module Form Positivity, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ModuleFormPositivity.lean

import Definitions.hex_5c.hex_ce.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PrStarFst
import Definitions.hex_1c.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TransferWordEntriesMem
import Definitions.hex_df.hex_30.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DualKernelLemmas
import Theorems.hex_22.hex_bd.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_herm
import Theorems.hex_e6.hex_c3.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_id
import Theorems.hex_87.hex_ff.Thm_Formalism_FourierDecayAlt_P_PBF_actP_smul
import Theorems.hex_d5.hex_c5.Thm_Formalism_FourierDecayAlt_P_PBF_blockMulVec_add
import Theorems.hex_55.hex_70.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_add

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace Formalism.FourierDecayAlt.P.PBF
open Finset Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5.HerA
open scoped ComplexConjugate
section Cls
variable {V : Type} [AddCommGroup V] [Module ℂ V]
structure SesqCls (U : Submodule ℂ V) (β : V → V → ℂ) : Prop where
  herm : ∀ x ∈ U, ∀ y ∈ U, β y x = conj (β x y)
  add_left : ∀ x ∈ U, ∀ x' ∈ U, ∀ y ∈ U, β (x + x') y = β x y + β x' y
  smul_left : ∀ x ∈ U, ∀ y ∈ U, ∀ c : ℂ, β (c • x) y = c * β x y
variable {U : Submodule ℂ V} {β : V → V → ℂ}
theorem SesqCls.add_right (hβ : SesqCls U β) {x y y' : V} (hx : x ∈ U) (hy : y ∈ U) (hy' : y' ∈ U) :
    β x (y + y') = β x y + β x y' := by
  rw [hβ.herm _ (U.add_mem hy hy') _ hx, hβ.add_left _ hy _ hy' _ hx, map_add, ← hβ.herm _ hy _ hx,
    ← hβ.herm _ hy' _ hx]
theorem SesqCls.smul_right (hβ : SesqCls U β) {x y : V} (hx : x ∈ U) (hy : y ∈ U) (c : ℂ) :
    β x (c • y) = conj c * β x y := by
  rw [hβ.herm _ (U.smul_mem c hy) _ hx, hβ.smul_left _ hy _ hx, map_mul, ← hβ.herm _ hy _ hx]
def adjB (U : Submodule ℂ V) (β : V → V → ℂ) (hβ : SesqCls U β) : StarSubalgebra ℂ (Q.Pr V) where
  carrier := {a | (∀ x ∈ U, a.1 x ∈ U) ∧ (∀ x ∈ U, a.2.unop x ∈ U) ∧
    ∀ x ∈ U, ∀ y ∈ U, β (a.1 x) y = β x (a.2.unop y)}
  mul_mem' := by
    rintro a b ⟨ha1, ha2, ha⟩ ⟨hb1, hb2, hb⟩
    refine ⟨fun x hx => ha1 _ (hb1 x hx), fun x hx => hb2 _ (ha2 x hx), fun x hx y hy => ?_⟩
    change β (a.1 (b.1 x)) y = β x (b.2.unop (a.2.unop y))
    rw [ha _ (hb1 x hx) y hy, hb x hx _ (ha2 y hy)]
  add_mem' := by
    rintro a b ⟨ha1, ha2, ha⟩ ⟨hb1, hb2, hb⟩
    refine ⟨fun x hx => U.add_mem (ha1 x hx) (hb1 x hx), fun x hx => U.add_mem (ha2 x hx) (hb2 x hx),
      fun x hx y hy => ?_⟩
    change β (a.1 x + b.1 x) y = β x (a.2.unop y + b.2.unop y)
    rw [hβ.add_left _ (ha1 x hx) _ (hb1 x hx) _ hy, hβ.add_right hx (ha2 y hy) (hb2 y hy), ha x hx y hy,
      hb x hx y hy]
  algebraMap_mem' := by
    intro c
    refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx y hy => ?_⟩
    · show (algebraMap ℂ (Module.End ℂ V) c) x ∈ U
      rw [Module.algebraMap_end_apply]; exact U.smul_mem c hx
    · show (algebraMap ℂ (Module.End ℂ V) (conj c)) x ∈ U
      rw [Module.algebraMap_end_apply]; exact U.smul_mem _ hx
    · show β ((algebraMap ℂ (Module.End ℂ V) c) x) y = β x ((algebraMap ℂ (Module.End ℂ V) (conj c)) y)
      rw [Module.algebraMap_end_apply, Module.algebraMap_end_apply, hβ.smul_left x hx y hy,
        hβ.smul_right hx hy, Complex.conj_conj]
  star_mem' := by
    rintro a ⟨ha1, ha2, ha⟩
    refine ⟨ha2, ha1, fun x hx y hy => ?_⟩
    show β (a.2.unop x) y = β x (a.1 y)
    rw [hβ.herm _ (ha1 y hy) _ hx, ha y hy x hx]
    exact hβ.herm _ hy _ (ha2 x hx)
end Cls
section Pair
variable {V : Type} [AddCommGroup V] [Module ℂ V] {S : Type} [Fintype S] [DecidableEq S]
variable {U : Submodule ℂ V} {β : V → V → ℂ}
def pairS (β : V → V → ℂ) (X X' : Ix S → V) : ℂ := ∑ z, β (X z) (X' z)
def InU (U : Submodule ℂ V) (X : Ix S → V) : Prop := ∀ z, X z ∈ U
theorem blockMulVec_apply_mem {M : SlopeTestRemainingChoices S (Q.Pr V)} (hM : ∀ a b, ∀ x ∈ U, (M a b).1 x ∈ U) {X : Ix S → V} (hX : InU U X) :
    InU U (actP M X) := fun a => U.sum_mem fun b _ => hM a b _ (hX b)
theorem pairS_smul_left (hβ : SesqCls U β) (c : ℂ) (X Y : Ix S → V) (hX : InU U X) (hY : InU U Y) :
    pairS β (c • X) Y = c * pairS β X Y := by
  unfold pairS
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun z _ => hβ.smul_left _ (hX z) _ (hY z) c
def frmU (hβ : SesqCls U β) (M : SlopeTestRemainingChoices S (Q.Pr V)) (hM : ∀ a b, ∀ x ∈ U, (M a b).1 x ∈ U) :
    F7.Sesq (Submodule.pi Set.univ (fun _ : Ix S => U)) :=
  LinearMap.mk₂'ₛₗ (RingHom.id ℂ) (starRingEnd ℂ) (fun X X' => pairS β (actP M X.1) X'.1)
    (fun X X' Y => by
      have hX : InU U X.1 := fun z => X.2 z (Set.mem_univ z)
      have hX' : InU U X'.1 := fun z => X'.2 z (Set.mem_univ z)
      have hY : InU U Y.1 := fun z => Y.2 z (Set.mem_univ z)
      show pairS β (actP M (X.1 + X'.1)) Y.1 = _
      rw [blockMulVec_add]
      unfold pairS
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun z _ => hβ.add_left _ (blockMulVec_apply_mem hM hX z) _ (blockMulVec_apply_mem hM hX' z) _ (hY z))
    (fun c X Y => by
      have hX : InU U X.1 := fun z => X.2 z (Set.mem_univ z)
      have hY : InU U Y.1 := fun z => Y.2 z (Set.mem_univ z)
      show pairS β (actP M (c • X.1)) Y.1 = c • pairS β (actP M X.1) Y.1
      rw [actP_smul, smul_eq_mul]
      exact pairS_smul_left hβ c _ _ (blockMulVec_apply_mem hM hX) hY)
    (fun X Y Y' => by
      have hX : InU U X.1 := fun z => X.2 z (Set.mem_univ z)
      have hY : InU U Y.1 := fun z => Y.2 z (Set.mem_univ z)
      have hY' : InU U Y'.1 := fun z => Y'.2 z (Set.mem_univ z)
      show pairS β (actP M X.1) (Y.1 + Y'.1) = _
      unfold pairS
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun z _ => hβ.add_right (blockMulVec_apply_mem hM hX z) (hY z) (hY' z))
    (fun c X Y => by
      have hX : InU U X.1 := fun z => X.2 z (Set.mem_univ z)
      have hY : InU U Y.1 := fun z => Y.2 z (Set.mem_univ z)
      show pairS β (actP M X.1) (c • Y.1) = (starRingEnd ℂ) c • pairS β (actP M X.1) Y.1
      unfold pairS
      rw [smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun z _ => hβ.smul_right (blockMulVec_apply_mem hM hX z) (hY z) c)
end Pair
section Ent
variable {A S : Type} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] [Fintype S] [DecidableEq S]
variable {𝒜 : StarSubalgebra ℂ A}
end Ent
section DK
variable {V : Type} [AddCommGroup V] [Module ℂ V] {S : Type} [Fintype S] [DecidableEq S]
variable {U : Submodule ℂ V} {β : V → V → ℂ}
end DK
end Formalism.FourierDecayAlt.P.PBF


