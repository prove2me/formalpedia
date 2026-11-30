-- Prove2me | Definitions.hex_79.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QxChain
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_QxChain
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T04:58:11.254262+00:00
-- url     : https://prove2.me/theorems/79cf1a7f-7445-4c3c-9835-272780b88c39
-- title:
--   Qx Chain
-- statement:
--   Definitions and structural lemmas for Qx Chain, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/QxChain.lean

import Definitions.hex_70.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChainRecursionFromSingleDescent
import Definitions.hex_20.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LemmaDDeterminantIdentity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_07.hex_8d.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_WRWeyl
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_00.hex_02.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_succ
import Theorems.hex_46.hex_3e.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_succ
import Theorems.hex_35.hex_7f.Thm_Formalism_FourierDecayAlt_P_Qx2_smooth_add
import Theorems.hex_87.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_smooth_smul
import Theorems.hex_c5.hex_52.Thm_Formalism_FourierDecayAlt_P_Qx2_smooth_zero
import Theorems.hex_c5.hex_b1.Thm_Formalism_FourierDecayAlt_P_Qx3_sf_add
import Theorems.hex_22.hex_26.Thm_Formalism_FourierDecayAlt_P_Qx3_sf_congr_on
import Theorems.hex_07.hex_de.Thm_Formalism_FourierDecayAlt_P_Qx3_sf_csmul
import Theorems.hex_c5.hex_55.Thm_Formalism_FourierDecayAlt_P_Qx3_sf_ofC
import Theorems.hex_89.hex_69.Thm_Formalism_FourierDecayAlt_P_Qx3_sf_smul
import Theorems.hex_51.hex_bb.Thm_Formalism_FourierDecayAlt_P_Qx3_sf_zero
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp
import Theorems.hex_59.hex_2e.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_hat_comp
import Theorems.hex_c7.hex_42.Thm_Formalism_FourierDecayAlt_P_Qx6_cd_gamma
import Theorems.hex_f6.hex_f7.Thm_Formalism_FourierDecayAlt_P_Qx6_open_const
import Theorems.hex_bc.hex_5b.Thm_Formalism_FourierDecayAlt_P_Qx6_open_step
import Theorems.hex_19.hex_9a.Thm_Formalism_FourierDecayAlt_P_Qx6_smooth_family_restriction
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] PI.QnWCellW.cN_val


set_option autoImplicit false
noncomputable section
section
open Matrix Finset Filter Topology
open scoped ContDiff
namespace Formalism.FourierDecayAlt.P.Qx6
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace HatData
variable {X : Type*} [AddCommGroup X] [Module ℂ X] {H : HatData X}
def Rep (H : HatData X) (T : X → X) (b : Module.End ℂ H.V) : Prop := H.Good T ∧ H.hat T = b
theorem Rep.comp {T S : X → X} {b b' : Module.End ℂ H.V} (h : Rep H T b) (h' : Rep H S b') :
    Rep H (fun x => T (S x)) (b * b') := by
  obtain ⟨h1, h2⟩ := h
  obtain ⟨h1', h2'⟩ := h'
  exact And.intro (h1.comp h1') (by rw [hat_comp h1 h1', h2, h2'])
end HatData
variable {k r : ℕ}
section Lev
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {i : Fin (r + 1)} {D : Set (Mx k r)}
open Classical in

def cut0 (i : Fin (r + 1)) (D : Set (Mx k r)) : (Mx k r → E) →ₗ[ℂ] (Mx k r → E) where
  toFun := fun f g => if g ∈ Glev k r i ∩ D then f g else 0
  map_add' := fun f f' => by
    funext g
    by_cases h : g ∈ Glev k r i ∩ D
    · simp only [Pi.add_apply, if_pos h]
    · simp only [Pi.add_apply, if_neg h, add_zero]
  map_smul' := fun s f => by
    funext g
    by_cases h : g ∈ Glev k r i ∩ D
    · simp only [Pi.smul_apply, if_pos h, RingHom.id_apply]
    · simp only [Pi.smul_apply, if_neg h, RingHom.id_apply, smul_zero]
theorem level_restriction_apply_on (f : Mx k r → E) {g : Mx k r} (hg : g ∈ Glev k r i ∩ D) : cut0 i D f g = f g := by
  simp only [cut0, LinearMap.coe_mk, AddHom.coe_mk]
  split_ifs with h'
  rfl
theorem level_restriction_eq_iff (f f' : Mx k r → E) : cut0 i D f = cut0 i D f' ↔ ∀ g ∈ Glev k r i ∩ D, f g = f' g := by
  constructor
  · intro h g hg
    rw [← level_restriction_apply_on f hg, ← level_restriction_apply_on f' hg, h]
  · intro h
    funext g
    simp only [cut0, LinearMap.coe_mk, AddHom.coe_mk]
    split_ifs with hg
    · exact h g hg
    · rfl
def levData (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] (i : Fin (r + 1)) {D : Set (Mx k r)}
    (hD : IsOpen D) : HatData (Mx k r → E) where
  G := { carrier := {f | SmoothLev k r i D f}
         zero_mem' := Qx2.smooth_zero
         add_mem' := fun h h' => Qx2.smooth_add h h'
         smul_mem' := fun s _ h => Qx2.smooth_smul h s }
  N := cut0 i D
  N_mem := fun f h => smooth_congr hD h (fun _ hg => level_restriction_apply_on f hg)
  N_idem := fun f => (level_restriction_eq_iff _ _).2 (fun _ hg => level_restriction_apply_on f hg)
def E0 (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] (i : Fin (r + 1)) {D : Set (Mx k r)} (hD : IsOpen D)
    (a b : Fin (mdim k r i)) : Module.End ℂ (levData E i hD).V :=
  (levData E i hD).hat (EH k r (posL k r i a) (posL k r i b))
end Lev
end Formalism.FourierDecayAlt.P.Qx6
end
section
open Matrix Finset Filter Topology
open scoped ContDiff
namespace Formalism.FourierDecayAlt.P.Qx6
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
section Ring
variable {A : Type*} [Ring A] [Algebra ℂ A] {n : ℕ} (E : Fin n → Fin n → A)
variable {E}
end Ring
section Bridge
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {i : Fin (r + 1)} {D : Set (Mx k r)}
end Bridge
section Border
variable {A : Type} [Ring A] [Algebra ℂ A] {n m : ℕ} {E : Fin n → Fin n → A} {e es : Fin n} {v : Fin m → Fin n}
end Border
end Formalism.FourierDecayAlt.P.Qx6
end
section
open Matrix Finset Filter Topology
open scoped ContDiff
namespace Formalism.FourierDecayAlt.P.Qx6
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
section SF
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {L : Fin (r + 1)} {Dc : (Fin r → ℂ) → Set (Mx k r)}
def sfData (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] (L : Fin (r + 1))
    {Dc : (Fin r → ℂ) → Set (Mx k r)} (ho : IsOpen (UU Dc)) : HatData (Fn k r E) :=
  mkData L Dc (SmoothFam k r L (UU Dc)) Qx3.sf_zero (fun _ _ h h' => Qx3.sf_add h h')
    (fun s _ h => Qx3.sf_csmul s h)
    (fun Φ h => Qx3.sf_congr_on ho (fun _ hx => hx) (fun x hx hxG => cutP_on Φ hx.1 hxG hx.2) h)
def mulF (a : Fn k r ℂ) (Φ : Fn k r E) : Fn k r E := fun c g => a c g • Φ c g
def mulB (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] (L : Fin (r + 1)) {Dc : (Fin r → ℂ) → Set (Mx k r)}
    (ho : IsOpen (UU Dc)) (a : Fn k r ℂ) : Module.End ℂ (sfData E L ho).V := (sfData E L ho).hat (mulF a)
end SF
section Prod
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
end Prod
end Formalism.FourierDecayAlt.P.Qx6
end
section
open Matrix Finset Filter Topology
open scoped ContDiff
namespace Formalism.FourierDecayAlt.P.Qx6
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
section Vals
end Vals
section PB
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {L : Fin (r + 1)} {Dc : (Fin r → ℂ) → Set (Mx k r)}
def opB (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] (L : Fin (r + 1)) {Dc : (Fin r → ℂ) → Set (Mx k r)}
    (ho : IsOpen (UU Dc)) (l : Fin r) (q : Fin 6) : Module.End ℂ (sfData E L ho).V :=
  (sfData E L ho).hat (crd (opL l q))
end PB
end Formalism.FourierDecayAlt.P.Qx6
end
section
open Matrix Finset Filter Topology
open scoped ContDiff
namespace Formalism.FourierDecayAlt.P.Qx6
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
section IntGen
variable {V₀ V₁ : Type*} [AddCommGroup V₀] [Module ℂ V₀] [AddCommGroup V₁] [Module ℂ V₁]
  (ρ : V₀ →ₗ[ℂ] V₁) (VL : Submodule ℂ V₀)
def IntQ (T : Module.End ℂ V₀) (T' : Module.End ℂ V₁) : Prop :=
  (∀ F ∈ VL, T F ∈ VL) ∧ ∀ F ∈ VL, ρ (T F) = T' (ρ F)
variable {ρ VL}
end IntGen
section Idx
variable (k) {r : ℕ} (l : Fin r)
theorem mdim_eq : mdim k r l.castSucc = mdim k r l.succ + 1 + 1 := by
  have := l.isLt
  simp only [mdim, Fin.coe_castSucc, Fin.val_succ]
  omega
def e0 : Fin (mdim k r l.castSucc) := ⟨0, by rw [mdim_eq]; omega⟩
def es0 : Fin (mdim k r l.castSucc) := ⟨mdim k r l.succ + 1, by rw [mdim_eq]; omega⟩
def v0 (j : Fin (mdim k r l.succ)) : Fin (mdim k r l.castSucc) := ⟨j.val + 1, by rw [mdim_eq]; omega⟩
end Idx
end Formalism.FourierDecayAlt.P.Qx6
end
section
open Matrix Finset Filter Topology
open scoped ContDiff
namespace Formalism.FourierDecayAlt.P.Qx6
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
section Rho
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
theorem sf_const_fam {i : Fin (r + 1)} {D : Set (Mx k r)} {f : Mx k r → E} (h : SmoothLev k r i D f) :
    SmoothFam k r i (UU fun _ => D) (fun _ => f) := by
  intro x₀ hx₀ hg₀
  obtain ⟨U, F, hU, hgU, hF, hf⟩ := h x₀.2 ⟨hg₀, hx₀.2⟩
  exact ⟨{x : XX k r | x.2 ∈ U}, fun x => F x.2, hU.preimage continuous_snd, hgU,
    hF.comp contDiff_snd.contDiffOn (fun _ hx => hx), fun x hx hxG => hf x.2 hx hxG⟩
def Dc1 (l : Fin r) (D : Set (Mx k r)) : (Fin r → ℂ) → Set (Mx k r) := stepD l (fun _ => D)
theorem ho1 (l : Fin r) {D : Set (Mx k r)} (hD : IsOpen D) : IsOpen (UU (Dc1 l D)) := open_step l (open_const hD)
def rr (l : Fin r) (F : Mx k r → E) : Fn k r E := fun c x => F (w1 k r l (c l) * x)
theorem sf_rr (hW : WeylLevelElementFacts) (l : Fin r) {D : Set (Mx k r)} {F : Mx k r → E} (h : SmoothLev k r l.castSucc D F) :
    SmoothFam k r l.succ (UU (Dc1 l D)) (rr l F) :=
  smooth_family_restriction hW l (sf_const_fam h) (fun _ hx => ⟨hx.1, hx.1, hx.2⟩)
def rho (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] (hW : WeylLevelElementFacts) (l : Fin r) {D : Set (Mx k r)}
    (hD : IsOpen D) : (levData E l.castSucc hD).V →ₗ[ℂ] (sfData E l.succ (ho1 l hD)).V where
  toFun := fun F => (sfData E l.succ (ho1 l hD)).toV (rr l F) (sf_rr hW l F.2.1)
  map_add' := fun F F' => Subtype.ext (by
    show cutP _ _ (rr l ((F : Mx k r → E) + (F' : Mx k r → E))) = cutP _ _ _ + cutP _ _ _
    rw [← map_add]
    rfl)
  map_smul' := fun s F => Subtype.ext (by
    show cutP _ _ (rr l (s • (F : Mx k r → E))) = s • cutP _ _ _
    rw [← map_smul]
    rfl)
def VLeft (z : Fin (2 * r + k + 1) → ℂ) (i : Fin (r + 1)) {D : Set (Mx k r)} (hD : IsOpen D) :
    Submodule ℂ (levData E i hD).V where
  carrier := {F | LeftEq k r z i D (F : Mx k r → E)}
  zero_mem' := fun _ _ _ _ => by simp
  add_mem' := fun {F F'} h h' g hg n hn => by
    show (F : Mx k r → E) (n * g) + (F' : Mx k r → E) (n * g) = _ • ((F : Mx k r → E) g + (F' : Mx k r → E) g)
    rw [h g hg n hn, h' g hg n hn, smul_add]
  smul_mem' := fun s F h g hg n hn => by
    show s • (F : Mx k r → E) (n * g) = _ • (s • (F : Mx k r → E) g)
    rw [h g hg n hn, smul_comm]
def keepAlg {V : Type*} [AddCommGroup V] [Module ℂ V] (W : Submodule ℂ V) : Subalgebra ℂ (Module.End ℂ V) where
  carrier := {T | ∀ F ∈ W, T F ∈ W}
  mul_mem' := fun h h' F hF => h _ (h' F hF)
  add_mem' := fun h h' F hF => W.add_mem (h F hF) (h' F hF)
  algebraMap_mem' := fun s F hF => by
    rw [Module.algebraMap_end_apply]
    exact W.smul_mem s hF
end Rho
section Keep
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
end Keep
end Formalism.FourierDecayAlt.P.Qx6
end
section
open Matrix Finset Filter Topology
open scoped ContDiff
namespace Formalism.FourierDecayAlt.P.Qx6
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
section Mult
variable {L : Fin (r + 1)} {Dc : (Fin r → ℂ) → Set (Mx k r)}
def aC (k : ℕ) {r : ℕ} (l : Fin r) : Fn k r ℂ := fun c _ => c l
def aCi (k : ℕ) {r : ℕ} (l : Fin r) : Fn k r ℂ := fun c _ => (c l)⁻¹
def aCb (k : ℕ) {r : ℕ} (l : Fin r) : Fn k r ℂ := fun c _ => star (c l)
def aCbi (k : ℕ) {r : ℕ} (l : Fin r) : Fn k r ℂ := fun c _ => (star (c l))⁻¹
def aG (k : ℕ) {r : ℕ} (l : Fin r) : Fn k r ℂ := fun c _ => ((‖c l‖ ^ (Mdim k r l - 1) : ℝ) : ℂ)
def aY (z : Fin (2 * r + k + 1) → ℂ) (L : Fin (r + 1)) (x : Fin (mdim k r L)) : Fn k r ℂ :=
  fun _ g => yv k r z L g x
def aYb (z : Fin (2 * r + k + 1) → ℂ) (L : Fin (r + 1)) (w : Fin (mdim k r L)) : Fn k r ℂ :=
  fun _ g => ybv k r z L g w
theorem sf_aG (l : Fin r) : SmoothFam k r L (UU Dc) (aG k l) :=
  Qx3.sf_ofC (cd_gamma l _) (fun _ hx => hx.1)
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
def mB (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] (L : Fin (r + 1)) {Dc : (Fin r → ℂ) → Set (Mx k r)}
    (ho : IsOpen (UU Dc)) {t : ℕ} (a b : Fin t → Fin (mdim k r L)) (u : ℂ) : Module.End ℂ (sfData E L ho).V :=
  (sfData E L ho).hat (grp (qminorOp (EH k r) (posL k r L ∘ a) (posL k r L ∘ b) u))
end Mult
section Base
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {z z' : Fin (2 * r + k + 1) → ℂ} {l : Fin r}
  {D : Set (Mx k r)}
end Base
end Formalism.FourierDecayAlt.P.Qx6
end
section
open Matrix Finset Filter Topology
open scoped ContDiff
namespace Formalism.FourierDecayAlt.P.Qx6
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
section IntJGen
variable {V₀ V₁ : Type*} [AddCommGroup V₀] [Module ℂ V₀] [AddCommGroup V₁] [Module ℂ V₁]
  (ρ : V₀ →ₗ[ℂ] V₁) (VL : Submodule ℂ V₀) (J₀ : V₀)
def IntJ (T : Module.End ℂ V₀) (T' : Module.End ℂ V₁) : Prop := T J₀ ∈ VL ∧ ρ (T J₀) = T' (ρ J₀)
variable {ρ VL J₀}
end IntJGen
section Border
variable {A : Type} [Ring A] [Algebra ℂ A] {n m : ℕ} {E : Fin n → Fin n → A} {e es : Fin n} {v : Fin m → Fin n}
end Border
end Formalism.FourierDecayAlt.P.Qx6
end
section
open Matrix Finset Filter Topology
open scoped ContDiff
namespace Formalism.FourierDecayAlt.P.Qx6
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
section Eval
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {z z' : Fin (2 * r + k + 1) → ℂ} {l : Fin r}
  {D : Set (Mx k r)}
def J0 (hD : IsOpen D) {J : Mx k r → E} (hJ : SmoothLev k r l.castSucc D J) : (levData E l.castSucc hD).V :=
  (levData E l.castSucc hD).toV J hJ
variable (E l) in
def bTee (hD : IsOpen D) (u : ℂ) : Module.End ℂ (sfData E l.succ (ho1 l hD)).V :=
  u • 1 + opB E l.succ (ho1 l hD) l 0
variable (E l) in
def bTss (hD : IsOpen D) (u : ℂ) : Module.End ℂ (sfData E l.succ (ho1 l hD)).V :=
  u • 1 - opB E l.succ (ho1 l hD) l 3
variable (E l) in
def scaledRowVectorOperator (hD : IsOpen D) (z : Fin (2 * r + k + 1) → ℂ) (w : Fin (mdim k r l.succ)) :
    Module.End ℂ (sfData E l.succ (ho1 l hD)).V :=
  mulB E l.succ (ho1 l hD) (aCi k l) * mulB E l.succ (ho1 l hD) (aYb z l.succ w)
variable (E l) in
def scaledColumnVectorOperator (hD : IsOpen D) (z : Fin (2 * r + k + 1) → ℂ) (x : Fin (mdim k r l.succ)) :
    Module.End ℂ (sfData E l.succ (ho1 l hD)).V :=
  mulB E l.succ (ho1 l hD) (aCbi k l) * mulB E l.succ (ho1 l hD) (aY z l.succ x)
variable (E l) in

def bE1 (hD : IsOpen D) (z z' : Fin (2 * r + k + 1) → ℂ) (u : ℂ) : Module.End ℂ (sfData E l.succ (ho1 l hD)).V :=
  mB E l.succ (ho1 l hD) id id (u - 1) * bTee E l hD u -
    ∑ w : Fin (mdim k r l.succ), ∑ x : Fin (mdim k r l.succ), ((((-1 : ℤ) ^ ((w : ℕ) + (x : ℕ)) : ℤ)) : ℂ) •
      (scaledRowVectorOperator E l hD z w * mB E l.succ (ho1 l hD) (skip1 w) (skip1 x) (u - 2) * (xv k r z' l.succ x • 1))
variable (E l) in

def borderedMinorLastColumn (hD : IsOpen D) (z z' : Fin (2 * r + k + 1) → ℂ) (u : ℂ) : Module.End ℂ (sfData E l.succ (ho1 l hD)).V :=
  bTss E l hD (u - (mdim k r l.succ : ℂ)) * mB E l.succ (ho1 l hD) id id u -
    ∑ w : Fin (mdim k r l.succ), ∑ x : Fin (mdim k r l.succ), ((((-1 : ℤ) ^ ((w : ℕ) + (x : ℕ)) : ℤ)) : ℂ) •
      (scaledColumnVectorOperator E l hD z x * mB E l.succ (ho1 l hD) (skip1 w) (skip1 x) u * (xbv k r z' l.succ w • 1))
variable (E l) in

def doubleRemovedMinorTerm (hD : IsOpen D) (z z' : Fin (2 * r + k + 1) → ℂ) (u : ℂ) : Module.End ℂ (sfData E l.succ (ho1 l hD)).V :=
  ∑ w : Fin (mdim k r l.succ), ∑ w' : Fin (mdim k r l.succ), ∑ x : Fin (mdim k r l.succ),
    ∑ x' : Fin (mdim k r l.succ), if w ≠ w' ∧ x ≠ x' then ((sg2 w w' * sg2 x x' : ℤ) : ℂ) •
      (scaledRowVectorOperator E l hD z w * scaledColumnVectorOperator E l hD z x *
        mB E l.succ (ho1 l hD) (skip2 (min w w') (max w w')) (skip2 (min x x') (max x x')) (u - 2) *
        ((xv k r z' l.succ x' * xbv k r z' l.succ w') • 1)) else 0
variable (E l) in

def capelliDetFirstFactorOrder (hD : IsOpen D) (z z' : Fin (2 * r + k + 1) → ℂ) (u : ℂ) : Module.End ℂ (sfData E l.succ (ho1 l hD)).V :=
  bTee E l hD u * mB E l.succ (ho1 l hD) id id (u - 1) * bTss E l hD (u - (mdim k r l.succ : ℂ) - 1)
  - (∑ w : Fin (mdim k r l.succ), ∑ x : Fin (mdim k r l.succ), ((((-1 : ℤ) ^ ((w : ℕ) + (x : ℕ)) : ℤ)) : ℂ) •
      (scaledColumnVectorOperator E l hD z x * bTee E l hD u * mB E l.succ (ho1 l hD) (skip1 w) (skip1 x) (u - 1) *
        (xbv k r z' l.succ w • 1)))
  - (∑ w : Fin (mdim k r l.succ), ∑ x : Fin (mdim k r l.succ), ((((-1 : ℤ) ^ ((w : ℕ) + (x : ℕ)) : ℤ)) : ℂ) •
      (scaledRowVectorOperator E l hD z w * mB E l.succ (ho1 l hD) (skip1 w) (skip1 x) (u - 2) *
        bTss E l hD (u - (mdim k r l.succ : ℂ) - 1) * (xv k r z' l.succ x • 1)))
  - doubleRemovedMinorTerm E l hD z z' u
variable (E l) in

def capelliDetSecondFactorOrder (hD : IsOpen D) (z z' : Fin (2 * r + k + 1) → ℂ) (u : ℂ) : Module.End ℂ (sfData E l.succ (ho1 l hD)).V :=
  bTss E l hD (u - (mdim k r l.succ : ℂ) - 1) * mB E l.succ (ho1 l hD) id id (u - 1) * bTee E l hD u
  - (∑ w : Fin (mdim k r l.succ), ∑ x : Fin (mdim k r l.succ), ((((-1 : ℤ) ^ ((w : ℕ) + (x : ℕ)) : ℤ)) : ℂ) •
      (scaledColumnVectorOperator E l hD z x * mB E l.succ (ho1 l hD) (skip1 w) (skip1 x) (u - 1) * bTee E l hD u *
        (xbv k r z' l.succ w • 1)))
  - (∑ w : Fin (mdim k r l.succ), ∑ x : Fin (mdim k r l.succ), ((((-1 : ℤ) ^ ((w : ℕ) + (x : ℕ)) : ℤ)) : ℂ) •
      (bTss E l hD (u - (mdim k r l.succ : ℂ) - 1) * scaledRowVectorOperator E l hD z w *
        mB E l.succ (ho1 l hD) (skip1 w) (skip1 x) (u - 2) * (xv k r z' l.succ x • 1)))
  - doubleRemovedMinorTerm E l hD z z' u
structure Rules : Prop where
  gl : EabGlLev
  ep : EabPres
  q : QMinorLeftH
  rr : RuleRight
  rl : RuleLeft
  rt : RuleTorus
  w : WeylLevelElementFacts
variable (R : Rules) (hz : inWb k r z) (hz' : inWb k r z') (hD : IsDom k r z z' l.castSucc D) {J : Mx k r → E}
  (hJ : SmoothLev k r l.castSucc D J) (hl : LeftEq k r z l.castSucc D J) (hr : RightEq k r z' l.castSucc D J)
end Eval
end Formalism.FourierDecayAlt.P.Qx6
end
section
open Matrix Finset Filter Topology
open scoped ContDiff
namespace Formalism.FourierDecayAlt.P.Qx6
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
section CellPt
end CellPt
end Formalism.FourierDecayAlt.P.Qx6
end
section
open Finset
namespace Formalism.FourierDecayAlt.P.Qx6
open Formalism.FourierDecayAlt.Q
end Formalism.FourierDecayAlt.P.Qx6
end
section
open Matrix Finset Filter Topology
open scoped ContDiff
namespace Formalism.FourierDecayAlt.P.Qx6
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
section TB
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {L : Fin (r + 1)} {Dc : (Fin r → ℂ) → Set (Mx k r)}
def tB (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] (L : Fin (r + 1)) {Dc : (Fin r → ℂ) → Set (Mx k r)}
    (ho : IsOpen (UU Dc)) (z z' : Fin (2 * r + k + 1) → ℂ) (Y : ℂ) (a b : Fin 2) :
    Module.End ℂ (sfData E L ho).V := (sfData E L ho).hat (QL k r z z' L Y a b)
def evP (ho : IsOpen (UU Dc)) (Ψ : (sfData E L ho).V) (c : Fin r → ℂ) (g : Mx k r) :
    Module.End ℂ (sfData E L ho).V →ₗ[ℂ] E where
  toFun := fun T => ((T Ψ : (sfData E L ho).V) : Fn k r E) c g
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl
end TB
end Formalism.FourierDecayAlt.P.Qx6
end
section
open Matrix Finset Filter Topology
open scoped ContDiff
namespace Formalism.FourierDecayAlt.P.Qx6
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
section Alg
variable {B : Type*} [Ring B] [Algebra ℂ B] {m : ℕ}
end Alg
section TForm
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {l : Fin r} {D : Set (Mx k r)}
  (hD : IsOpen D) (z z' : Fin (2 * r + k + 1) → ℂ) (Y : ℂ)
local notation "ho" => ho1 l hD
local notation "tt" => tB E l.succ (ho1 l hD) z z' Y
local notation "Ci" => mulB E l.succ (ho1 l hD) (aCi k l)
local notation "Cbi" => mulB E l.succ (ho1 l hD) (aCbi k l)
local notation "uu" => uC k r l.castSucc Y
end TForm
end Formalism.FourierDecayAlt.P.Qx6
end
section
open Matrix Finset Filter Topology
open scoped ContDiff
namespace Formalism.FourierDecayAlt.P.Qx6
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
section Fin
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {z z' : Fin (2 * r + k + 1) → ℂ} {l : Fin r}
  {D : Set (Mx k r)}
theorem restriction_to_next_level_smooth (hW : WeylLevelElementFacts) {J : Mx k r → E} (hJ : SmoothLev k r l.castSucc D J) :
    SmoothFam k r l.succ (UU (Dc1 l D)) (res1 k r l J) := Qx3.sf_smul (sf_aG l) (sf_rr hW l hJ)
end Fin
section Keys
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {l : Fin r} {D : Set (Mx k r)}
  (hD : IsOpen D) (z z' : Fin (2 * r + k + 1) → ℂ) (Y : ℂ)
local notation "tt" => tB E l.succ (ho1 l hD) z z' Y
local notation "mm" => mulB E l.succ (ho1 l hD)
local notation "uu" => uC k r l.castSucc Y
end Keys
section Entries
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {z z' : Fin (2 * r + k + 1) → ℂ} {l : Fin r}
  {D : Set (Mx k r)} (R : Rules) (hz : inWb k r z) (hz' : inWb k r z') (hD : IsDom k r z z' l.castSucc D)
  {J : Mx k r → E} (hs : SmoothLev k r l.castSucc D J) (hl : LeftEq k r z l.castSucc D J)
  (hr : RightEq k r z' l.castSucc D J) (Y : ℂ) {c : Fin r → ℂ} (hc : c ∈ OmX r) {g : Mx k r}
  (hg : g ∈ Glev k r l.succ) (hgD : g ∈ Dc1 l D c)
local notation "mm" => mulB E l.succ (ho1 l (And.left hD))
local notation "uu" => uC k r l.castSucc Y
local notation "ev" => evP (ho1 l (And.left hD)) (rho E (Rules.w R) l (And.left hD) (J0 (And.left hD) hs)) c g
end Entries
end Formalism.FourierDecayAlt.P.Qx6
end
namespace Formalism.FourierDecayAlt.P
end Formalism.FourierDecayAlt.P
end


