-- Prove2me | Definitions.hex_00.hex_21.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_RelativeLiftCosieves_FormUniq
-- name    : Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_RelativeLiftCosieves_FormUniq
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T09:51:36.138717+00:00
-- url     : https://prove2.me/theorems/0021bf45-1272-50ae-978a-7909cef2ee0a
-- title:
--   Form Uniq
-- statement:
--   Definitions and structural lemmas for Form Uniq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/RelativeLiftCosieves/FormUniq.lean

import Definitions.hex_fd.hex_89.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_RelativeLiftCosieves_LiftsNonempty
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_d0.hex_49.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StCocycle
import Theorems.hex_f3.hex_16.Thm_GlobalTheory_CatH_DSq_d_d
import Theorems.hex_d7.hex_69.Thm_GlobalTheory_CompanionTheory_GrForm_ev_nat
import Theorems.hex_41.hex_fe.Thm_GlobalTheory_CompanionTheory_InitialCoh_val_zero
import Theorems.hex_16.hex_8f.Thm_GlobalTheory_LogCris_Thick_J_le_pdPow_one
import Theorems.hex_94.hex_cb.Thm_GlobalTheory_LogCris_Thick_pdPow_zero
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6


set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris
universe u v
namespace CrystallineSemistableComparison.Onto.FormUniqueness
open CrystallineSemistableComparison.Onto Pb HT CH
section Gen
variable {R : Type} [CommRing R] {C : Type u} [Category.{v} C]
def Fm (A : C ⥤ CommAlgCat.{0} R) (ℓ' : Cn (modF A) 0) : ∀ k : ℕ, (Fin k → Cn (modF A) 0) → Cn (modF A) k
  | 0, _ => ℓ'
  | k + 1, ℓ => (mulP A).cupC (p := 1) (q := k) (n := k + 1) (Nat.add_comm 1 k) (d (modF A) 0 (ℓ 0))
      (Fm A ℓ' k fun j => ℓ j.succ)
variable (A : C ⥤ CommAlgCat.{0} R)
theorem Fm_succ (ℓ' : Cn (modF A) 0) (k : ℕ) (ℓ : Fin (k + 1) → Cn (modF A) 0) :
    Fm A ℓ' (k + 1) ℓ = (mulP A).cupC (p := 1) (q := k) (n := k + 1) (Nat.add_comm 1 k) (d (modF A) 0 (ℓ 0))
      (Fm A ℓ' k fun j => ℓ j.succ) := rfl
def tv {m p : ℕ} (s : ComposableArrows C m) (f : Cn (modF A) p) (g : Fin (p + 1) → Fin (m + 1)) (hg : Monotone g) :
    A.obj (s.obj (Fin.last m)) := term (modF A) s f g hg
end Gen
section Spec
variable {K : Type} [Field K] {Z : Scheme.{0}} (q : Z ⟶ Spec (CommRingCat.of K)) (V : Z.Opens)
abbrev AF : (inU q V).FullSubcategory ⥤ CommAlgCat.{0} K := (inU q V).ι ⋙ thA (smFun Z q)
def InF {n : ℕ} (r : ℕ) (x : Cn (modF (AF q V)) n) : Prop :=
  ∀ s : ComposableArrows (inU q V).FullSubcategory n,
    (x s : (s.obj (Fin.last n)).obj.B) ∈ (s.obj (Fin.last n)).obj.pdPow r
variable {q V}
theorem tv_mem {m p r : ℕ} (s : ComposableArrows (inU q V).FullSubcategory m) (f : Cn (modF (AF q V)) p)
    (hf : InF q V r f) (g : Fin (p + 1) → Fin (m + 1)) (hg : Monotone g) :
    (tv (AF q V) s f g hg : (s.obj (Fin.last m)).obj.B) ∈ (s.obj (Fin.last m)).obj.pdPow r :=
  dividedPowerFiltration_map (s.map (homOfLE (Fin.le_last (g (Fin.last p))))).hom.dp r (hf (hg.functor ⋙ s))
theorem InF.lev0 {n : ℕ} (x : Cn (modF (AF q V)) n) : InF q V 0 x := fun s => by
  rw [Thick.pdPow_zero]; trivial
theorem InF.add {n r : ℕ} {x y : Cn (modF (AF q V)) n} (hx : InF q V r x) (hy : InF q V r y) : InF q V r (x + y) :=
  fun s => Submodule.add_mem _ (hx s) (hy s)
theorem InF.sub {n r : ℕ} {x y : Cn (modF (AF q V)) n} (hx : InF q V r x) (hy : InF q V r y) : InF q V r (x - y) :=
  fun s => Submodule.sub_mem _ (hx s) (hy s)
theorem InF.zsmul {n r : ℕ} (c : ℤ) {x : Cn (modF (AF q V)) n} (hx : InF q V r x) : InF q V r (c • x) :=
  fun s => zsmul_mem (hx s) c
theorem InF.cob {n r : ℕ} {x : Cn (modF (AF q V)) n} (hx : InF q V r x) : InF q V r (d (modF (AF q V)) n x) := fun s => by
  have e : @Eq (s.obj (Fin.last (n + 1))).obj.B (d (modF (AF q V)) n x s) (∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
      (tv (AF q V) s x i.succAbove (Fin.strictMono_succAbove i).monotone : (s.obj (Fin.last (n + 1))).obj.B)) := rfl
  rw [e]
  refine Ideal.sum_mem ((s.obj (Fin.last (n + 1))).obj.pdPow r) fun i _ => ?_
  exact zsmul_mem (tv_mem s x hx _ _) _
theorem InF.cup {p p' n r r' r'' : ℕ} (h : p + p' = n) (hr : r + r' = r'') {f : Cn (modF (AF q V)) p}
    {f' : Cn (modF (AF q V)) p'} (hf : InF q V r f) (hf' : InF q V r' f') :
    InF q V r'' ((mulP (AF q V)).cupC h f f') := fun s => by
  subst hr
  have := dividedPowerFiltration_mul (s.obj (Fin.last n)).obj.δ r r' (tv_mem s f hf (front h) (front_mono h))
    (tv_mem s f' hf' (back h) (back_mono h))
  exact this
def cz (v : ∀ T : (inU q V).FullSubcategory, T.obj.B) : Cn (modF (AF q V)) 0 := fun s => v (s.obj (Fin.last 0))
def IsL (g : Sec q V) (v : ∀ T : (inU q V).FullSubcategory, T.obj.B) : Prop :=
  ∀ T, Ideal.Quotient.mk T.obj.J (v T) =
    ev (γ := dividedPowersBot K) (p := 0) (q := q) (κ := Ideal.Quotient.mk ⊥) T.obj T.property g
theorem mk_tv {g : Sec q V} {v : ∀ T : (inU q V).FullSubcategory, T.obj.B} (hv : IsL g v) {m : ℕ}
    (s : ComposableArrows (inU q V).FullSubcategory m) (k : Fin (0 + 1) → Fin (m + 1)) (hk : Monotone k) :
    Ideal.Quotient.mk (s.obj (Fin.last m)).obj.J (tv (AF q V) s (cz v) k hk) =
      ev (γ := dividedPowersBot K) (p := 0) (q := q) (κ := Ideal.Quotient.mk ⊥) (s.obj (Fin.last m)).obj
        (s.obj (Fin.last m)).property g := by
  have e : Ideal.Quotient.mk (s.obj (Fin.last m)).obj.J (tv (AF q V) s (cz v) k hk) =
      Ideal.quotientMap _ (s.map (homOfLE (Fin.le_last (k (Fin.last 0))))).hom.φ
        (s.map (homOfLE (Fin.le_last (k (Fin.last 0))))).hom.hle
        (Ideal.Quotient.mk (s.obj (k (Fin.last 0))).obj.J (v (s.obj (k (Fin.last 0))))) := rfl
  rw [e, hv]
  exact (GlobalTheory.CompanionTheory.GrForm.ev_nat (s.map (homOfLE (Fin.le_last (k (Fin.last 0))))).hom _ _ g).symm
theorem dcz_mem {g : Sec q V} {v : ∀ T : (inU q V).FullSubcategory, T.obj.B} (hv : IsL g v) :
    InF q V 1 (d (modF (AF q V)) 0 (cz v)) := fun s => by
  have e : @Eq (s.obj (Fin.last 1)).obj.B (d (modF (AF q V)) 0 (cz v) s) (∑ i : Fin 2, (-1 : ℤ) ^ (i : ℕ) •
      (tv (AF q V) s (cz v) i.succAbove (Fin.strictMono_succAbove i).monotone : (s.obj (Fin.last 1)).obj.B)) := rfl
  rw [e, Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_smul, ← sub_eq_add_neg]
  exact Thick.J_le_pdPow_one _ (Ideal.Quotient.eq.1 ((mk_tv hv s _ _).trans (mk_tv hv s _ _).symm))
theorem Fm_mem (ℓ' : Cn (modF (AF q V)) 0) : ∀ (k : ℕ) (ℓ : Fin k → Cn (modF (AF q V)) 0),
    (∀ j, InF q V 1 (d _ 0 (ℓ j))) → InF q V k (Fm (AF q V) ℓ' k ℓ)
  | 0, ℓ, _ => InF.lev0 _
  | k + 1, ℓ, hℓ => InF.cup _ (Nat.add_comm 1 k) (hℓ 0) (Fm_mem ℓ' k _ fun j => hℓ j.succ)
theorem dFm_mem (ℓ' : Cn (modF (AF q V)) 0) (h₀ : InF q V 1 (d _ 0 ℓ')) : ∀ (k : ℕ) (ℓ : Fin k → Cn (modF (AF q V)) 0),
    (∀ j, InF q V 1 (d _ 0 (ℓ j))) → InF q V (k + 1) (d _ k (Fm (AF q V) ℓ' k ℓ))
  | 0, ℓ, _ => h₀
  | k + 1, ℓ, hℓ => by
    have e := CrystallineSemistableComparison.P.leibniz (mulP (AF q V)) (Nat.add_comm 1 k) (d _ 0 (ℓ 0)) (Fm (AF q V) ℓ' k fun j => ℓ j.succ)
    have hdd : d (modF (AF q V)) 1 (d (modF (AF q V)) 0 (ℓ 0)) = 0 := d_d _ 0 _
    rw [Fm_succ, e, hdd, map_zero, LinearMap.zero_apply, zero_add]
    exact InF.zsmul _ (InF.cup _ (by omega) (hℓ 0) (dFm_mem ℓ' h₀ k _ fun j => hℓ j.succ))
end Spec
section Quot
variable {K : Type} [Field K] {Z : Scheme.{0}} (q : Z ⟶ Spec (CommRingCat.of K)) (V : Z.Opens)
abbrev SqF (a : ℕ) : (inU q V).FullSubcategory ⥤ ModuleCat.{0} K :=
  sq ((thFil (smFun Z q) (a : ℤ)).res (inU q V).ι) ((thFil (smFun Z q) ((a : ℤ) + 1)).res (inU q V).ι)
variable {q V}
def mkC {n a : ℕ} (z : Cn (modF (AF q V)) n) (hz : InF q V a z) : Cn (SqF q V a) n :=
  fun s => sqMk _ _ (z s) (hz s)
theorem mkC_eq_zero {n a : ℕ} (z : Cn (modF (AF q V)) n) (hz : InF q V a z) (hz' : InF q V (a + 1) z) :
    mkC z hz = 0 := by
  funext s
  apply Subtype.ext
  show Ideal.Quotient.mk ((s.obj (Fin.last n)).obj.pdPow ((a : ℤ) + 1).toNat) (z s) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem]
  show (z s : (s.obj (Fin.last n)).obj.B) ∈ (s.obj (Fin.last n)).obj.pdPow ((a : ℤ) + 1).toNat
  rw [show ((a : ℤ) + 1).toNat = a + 1 by omega]
  exact hz' s
theorem d_mkC {n a : ℕ} (z : Cn (modF (AF q V)) n) (hz : InF q V a z) :
    d (SqF q V a) n (mkC z hz) = mkC (d _ n z) hz.cob := by
  funext s
  have e : d (SqF q V a) n (mkC z hz) s = ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
      term (SqF q V a) s (mkC z hz) i.succAbove (Fin.strictMono_succAbove i).monotone := rfl
  rw [e]
  apply Subtype.ext
  rw [Submodule.coe_sum]
  show _ = Ideal.Quotient.mk _ (∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
    (tv (AF q V) s z i.succAbove (Fin.strictMono_succAbove i).monotone : (s.obj (Fin.last (n + 1))).obj.B))
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul]
  rfl
theorem mkC_cocycle {a : ℕ} (z : Cn (modF (AF q V)) a) (hz : InF q V a z) (hd : InF q V (a + 1) (d _ a z)) :
    d (SqF q V a) a (mkC z hz) = 0 := by
  rw [d_mkC]
  exact mkC_eq_zero _ _ hd
variable (q V) in

abbrev FL (Λ : Lifts q V) {a : ℕ} (g₀ : Sec q V) (g : Fin a → Sec q V) : Cn (modF (AF q V)) a :=
  Fm (AF q V) (cz fun T => Λ.v T g₀) a fun j => cz fun T => Λ.v T (g j)
theorem isL (Λ : Lifts q V) (x : Sec q V) : IsL x (fun T => Λ.v T x) := fun T => Λ.hv T x
theorem FL_mem (Λ : Lifts q V) {a : ℕ} (g₀ : Sec q V) (g : Fin a → Sec q V) : InF q V a (FL q V Λ g₀ g) :=
  Fm_mem _ a _ fun j => dcz_mem (isL Λ (g j))
theorem FL_dmem (Λ : Lifts q V) {a : ℕ} (g₀ : Sec q V) (g : Fin a → Sec q V) :
    InF q V (a + 1) (d _ a (FL q V Λ g₀ g)) :=
  dFm_mem _ (dcz_mem (isL Λ g₀)) a _ fun j => dcz_mem (isL Λ (g j))
variable (q V) in

def clsL (Λ : Lifts q V) {a : ℕ} (g₀ : Sec q V) (g : Fin a → Sec q V) : CH.H (SqF q V a) a :=
  (CH.cx (SqF q V a)).cls (mkC (FL q V Λ g₀ g) (FL_mem Λ g₀ g)) (mkC_cocycle _ _ (FL_dmem Λ g₀ g))
end Quot
end CrystallineSemistableComparison.Onto.FormUniqueness
namespace CrystallineSemistableComparison.Onto
open FormUniqueness
end CrystallineSemistableComparison.Onto


