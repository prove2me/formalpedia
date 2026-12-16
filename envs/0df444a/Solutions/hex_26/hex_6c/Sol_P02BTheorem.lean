-- Prove2me | solution 1 for P02BTheorem
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-15T23:57:10.090094+00:00
-- url     : https://prove2.me/submissions/0db6e0bc-4d66-4dd6-8ce5-fa347165d50a

module
public import Definitions.hex_cb.hex_7d.Def_P02BResult
@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 500000
noncomputable section
namespace BoundaryFlow
open Finset Module
variable {E V C : Type} [Fintype E] [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
variable {a b : E → V} {c : V → C} {d : ℕ}

private theorem pushes (a : E → V) (x : E → B d) : push d a x = ∑ i : E, Pi.single (a i) (x i) := by
  simp only [push,LinearMap.sum_apply,LinearMap.comp_apply,LinearMap.single_apply,LinearMap.proj_apply]
private theorem basis [DecidableEq E] (a : E → V) (i) (w : B d) :
    push d a (Pi.single i w) = Pi.single (a i) w := by
  rw [pushes,sum_eq_single i]
  · simp
  · intro j _ h;simp [h]
  · simp
private theorem compose (a : E → V) (c : V → C) (x : E → B d) :
    push d c (push d a x) = push d (c ∘ a) x := by
  rw [pushes a,map_sum,pushes];simp only [basis,Function.comp_apply]
private theorem self (x : V → B d) : push d id x = x := by
  rw [pushes];funext i;rw [sum_apply,sum_eq_single i]
  · simp
  · intro j _ h;simp [Ne.symm h]
  · simp
private theorem onto (d) (h : Function.Surjective c) : Function.Surjective (push d c) := by
  obtain ⟨p,e⟩ := h.hasRightInverse
  intro y;refine ⟨push d p y,?_⟩
  rw [compose,show c ∘ p = id from funext e,self]
private theorem along (parts : Parts a b c) (x y : V) (eq : c x = c y) (z : B d) :
    Pi.single x z - Pi.single y z ∈ LinearMap.range (net d a b) := by
  classical
  have path := (parts.2 x y).mp eq
  clear eq
  induction path with
  | rel x y he =>
    obtain ⟨i,rfl,rfl⟩ := he
    exact ⟨Pi.single i z,by simp [net,basis]⟩
  | refl x => simp
  | symm x y _ ih => simpa only [neg_sub] using (LinearMap.range (net d a b)).neg_mem ih
  | trans x y z _ _ ih jh => simpa only [sub_add_sub_cancel] using (LinearMap.range (net d a b)).add_mem ih jh

private theorem exactness (parts : Parts a b c) (d) :
    LinearMap.range (net d a b) = LinearMap.ker (push d c) := by
  ext x;constructor
  · rintro ⟨y,rfl⟩
    have eq : c ∘ a = c ∘ b := funext fun i => (parts.2 _ _).mpr (.rel _ _ ⟨i,rfl,rfl⟩)
    rw [LinearMap.mem_ker,net,LinearMap.sub_apply,map_sub,compose,compose,eq,sub_self]
  · intro hx
    obtain ⟨p,ep⟩ := parts.1.hasRightInverse
    have sum : (∑ v : V, (Pi.single v (x v) - Pi.single (p (c v)) (x v))) ∈ LinearMap.range (net d a b) := by
      apply Submodule.sum_mem;intro v _;exact along parts _ _ (ep (c v)).symm _
    rw [sum_sub_distrib] at sum
    have h₁ : (∑ v : V, Pi.single v (x v)) = x := (pushes id x).symm.trans (self _)
    have h₂ : (∑ v : V, (Pi.single (p (c v)) (x v) : V → B d)) = 0 := by
      rw [←show push d (p ∘ c) x = ∑ v : V, Pi.single (p (c v)) (x v) from pushes _ _,←compose,
         LinearMap.mem_ker.mp hx,map_zero]
    rwa [h₁,h₂,sub_zero] at sum

private theorem rank (parts : Parts a b c) (d) : finrank F (LinearMap.ker (net d a b)) =
    d * (Fintype.card E + Fintype.card C - Fintype.card V) := by
  have dimension (J : Type) [Fintype J] : finrank F (J → B d) = Fintype.card J * d := by
    rw [Module.finrank_pi_fintype];simp [B]
  have h := (net d a b).finrank_range_add_finrank_ker
  have w := (push d c).finrank_range_add_finrank_ker
  rw [exactness parts,dimension] at h
  rw [LinearMap.range_eq_top.mpr (onto d parts.1),finrank_top,dimension,dimension] at w
  rw [Nat.mul_sub, Nat.mul_add, Nat.mul_comm d (Fintype.card E),Nat.mul_comm d (Fintype.card C),
    Nat.mul_comm d (Fintype.card V)]
  omega

private theorem solve (parts : Parts a b c) (q : V → B d) :
    (∃ x, net d a b x=q) ↔ push d c q=0 := by
  change q ∈ LinearMap.range (net d a b) ↔ _
  rw [exactness parts,LinearMap.mem_ker]
private theorem reduce {I : Type} [Fintype I] (L R : Side I d) (z : I → B d) :
    Feasible L R z ↔ net d (left L R) (right L R) z = rhs L R := by
  let a := push d (L.c ∘ L.port) z
  let b := push d (R.c ∘ R.port) z
  have lhs (j) : net d (left L R) (right L R) z (Sum.inl j) = a j := by
    unfold net left right a;rw [LinearMap.sub_apply,Pi.sub_apply,pushes,pushes,pushes]
    simp [sum_apply,Pi.single_apply]
  have rightSide (j) : net d (left L R) (right L R) z (Sum.inr j) = -b j := by
    unfold net left right b;rw [LinearMap.sub_apply,Pi.sub_apply,pushes,pushes,pushes]
    simp [sum_apply,Pi.single_apply]
  rw [Feasible,solve L.exactParts,solve R.exactParts,map_sub,map_add,compose,compose,sub_eq_zero,eq_neg_iff_add_eq_zero.symm]
  constructor
  · rintro ⟨h,k⟩;funext j;cases j with
    | inl i => exact (lhs i).trans (congrFun h.symm i)
    | inr i => exact (rightSide i).trans (congrFun k.symm i)
  · intro e;exact ⟨funext fun j => (congrFun e.symm _).trans (lhs j),
      funext fun j => (congrFun e.symm _).trans (rightSide j)⟩

private theorem theoremMain : Formula := by
  intro d e L R h w parts
  refine ⟨?_,LinearMap.ker (net d (left L R) (right L R)),?_,?_⟩
  · simp_rw [reduce];exact solve parts _
  · simpa using rank parts d
  · intro z hz z';rw [reduce] at hz;rw [reduce,LinearMap.mem_ker,map_sub,hz,sub_eq_zero]
end BoundaryFlow
end

theorem solution : BoundaryFlow.Formula := by
  exact BoundaryFlow.theoremMain
