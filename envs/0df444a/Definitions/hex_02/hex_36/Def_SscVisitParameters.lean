-- Prove2me | Definitions.hex_02.hex_36.Def_SscVisitParameters
-- name    : SscVisitParameters
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:29:49.738815+00:00
-- url     : https://prove2.me/theorems/02366ca5-9c30-5bdd-9fa6-4896630bdd9f
-- title:
--   Uniform input-dependent size bounds
-- statement:
--   Choose a single polynomial in the input length bounding the data in every reachable graph.

import Definitions.hex_58.hex_3a.Def_SscFrameUsage
import Definitions.hex_6e.hex_5d.Def_SscVisitDepth
import Definitions.hex_84.hex_eb.Def_SscBranchSelection

namespace Ssc.D1.VisitParameters

open WordCode WordFunction Resources

def base (C N : ℕ) := 64+5*N+(C*N+1)+VisitCharges.shifts C N+VisitCharges.points C N+VisitCharges.precision C N+VisitCharges.count C N
def tagged (n : ℕ) := n+VertexRecord.bitBudget n n n n n n

private local instance : Add Bound := ⟨Bound.add⟩
private local instance : Mul Bound := ⟨Bound.mul⟩
private local instance {n : ℕ} : OfNat Bound n := ⟨Bound.const n⟩

theorem polynomial (C : ℕ) : ∃e,∀N≥2,tagged (base C N)≤N^e := by
  let x := Bound.size
  let c := Bound.const C
  let sh := 6*(c*x)
  let pt := 2*(2*c*x*(x+1)+1)
  let pr := c*x+64*(c*x)*x
  let n := 64+5*x+(c*x+1)+sh+pt+pr+3*(c*x)*pr
  let b := n+64*n*n
  let m := n*b
  let width := (n+1)*(n+1)*b
  let form := n+1+n*(2*n+1+width)
  let all_ := n+(n+3+1+(b+1)+(m+1)+(m*(b+1)+(n+1)+n*((2*n+1)+form+m*width)+(m+1)+m*((b+1)+form)))
  exact all_.power

theorem scalarRoom {C s n : ℕ} (le : s≤n) :
    5*n≤base C n ∧ VisitCharges.limit C s≤base C n ∧ VisitCharges.shifts C s≤base C n ∧
    VisitCharges.points C s≤base C n ∧ VisitCharges.precision C s≤base C n ∧ VisitCharges.count C s≤base C n := by
  have h0 := Nat.mul_le_mul_left C le
  have h1 : VisitCharges.limit C s≤C*s+1 := Nat.clog_le_of_le_pow (Nat.lt_two_pow_self.le)
  have a : VisitCharges.shifts C s≤VisitCharges.shifts C n := by unfold VisitCharges.shifts; gcongr
  have b : VisitCharges.points C s≤VisitCharges.points C n := by unfold VisitCharges.points; gcongr
  have c : VisitCharges.precision C s≤VisitCharges.precision C n := by unfold VisitCharges.precision; gcongr
  have d : VisitCharges.count C s≤VisitCharges.count C n := by unfold VisitCharges.count; gcongr
  unfold base; omega

theorem tags {s E p d k V n : ℕ} (hs : s≤n) (he : E≤n) (hp : p≤n) (hd : d≤n) (hk : k≤n) (hv : V≤n) :
    VertexRecord.bitBudget s E p d k V≤tagged n := by
  apply (show VertexRecord.bitBudget s E p d k V≤VertexRecord.bitBudget n n n n n n by dsimp only [VertexRecord.bitBudget]; gcongr).trans
  exact Nat.le_add_left _ _

theorem header (I : Input) : I.s+I.prec+I.ell+I.left+I.right+I.edges≤(encode I).length := by
  simp only [encode,encodePortNetwork,List.length_append,unary,List.length_replicate,List.length_cons,List.length_nil]
  omega

theorem degrees {s : ℕ} (hs : 2≤s) : degreeLimit s≤s := by
  apply Nat.ceil_le.mpr
  have b : (1:ℝ)≤s := by exact_mod_cast (by omega : 1≤s)
  exact (Real.rpow_le_rpow_of_exponent_le b (by norm_num : (9/10:ℝ)≤1)).trans_eq (Real.rpow_one _)

theorem population (C s : ℕ) : 2^(extensionDegree C s)≤VisitCharges.points C s := by
  have h := ModulusParameters.population (2*(C*s)*(s+1))
  unfold VisitCharges.points extensionDegree
  calc _ ≤ _ := h
       _ = _ := by ring

structure Bounds (C : ℕ) (I : Input) (d k : ℕ) (R : ℕ) : Prop where
  root : I.s+(encode I).length+2≤R
  height : VisitCharges.limit C I.s≤R
  width : d+1≤R
  levels : k+1≤R
  points : 2^(d+1)≤R
  shifts : VisitCharges.shifts C I.s≤R
  precision : VisitCharges.precision C I.s≤R
  count : VisitCharges.count C I.s≤R
  directory : ∀{A : Type} (G : PortNetwork A) (refs : Fin G.left ⊕ Fin G.right→VertexRecord I.left I.right d k),
    G.edges≤I.edges → G.left+G.right≤I.left+I.right+4*I.edges → (∀i,G.arity i≤I.s) →
    (∀i,(refs i).write.length≤VertexRecord.bitBudget I.s I.edges I.prec d k (I.left+I.right)) → (BirthDirectory.directory G refs).length≤R

theorem uniform (C : ℕ) : ∃e,∀ (I : Input) (d k : ℕ), d+1=extensionDegree C I.s → k+1=I.ell →
    let n := I.s+(encode I).length+2
    Bounds C I d k (n^e) := by
  obtain ⟨f,poly⟩ := polynomial C
  obtain ⟨g,dir⟩ := DirectoryBudget.result
  refine ⟨f*(g+1),?_⟩
  intro I d k dims len n
  let Q := base C n
  let T := tagged Q
  let R := n^(f*(g+1))
  have large : 2≤n := by dsimp [n]; omega
  have root : I.s≤n := by dsimp [n]; omega
  obtain ⟨five,height,sh,pt,pr,cnt⟩ := scalarRoom (C:=C) root
  have qT : Q≤T := Nat.le_add_right _ _
  have pT : T≤n^f := poly n large
  have rT : T≤R := pT.trans (Nat.pow_le_pow_right (by omega) (by nlinarith : f≤f*(g+1)))
  have qr : Q≤R := qT.trans rT
  have h := header I
  have input : (encode I).length≤n := by dsimp [n]; omega
  have nr : n≤Q := by change 5*n≤Q at five; omega
  have pp : 2^(d+1)≤Q := (dims ▸ population C I.s).trans pt
  have dd : d+1≤Q := (Nat.lt_two_pow_self (n:=d+1)).le.trans pp
  have kk : k+1≤Q := by omega
  refine ⟨nr.trans qr,height.trans qr,dd.trans qr,kk.trans qr,pp.trans qr,sh.trans qr,pr.trans qr,cnt.trans qr,?_⟩
  intro A G refs he hv ar fits
  have r : (BirthDirectory.directory G refs).length≤T^g :=
    dir G refs T (large.trans (nr.trans qT)) ((show G.edges≤Q by omega).trans qT)
      ((show G.left≤Q by omega).trans qT) ((show G.right≤Q by omega).trans qT)
      (fun i=>(ar i).trans (root.trans (nr.trans qT)))
      (fun i=>(fits i).trans (tags (n:=Q) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)))
  exact r.trans ((Nat.pow_le_pow_left pT _).trans ((pow_mul n f g).symm.le.trans
    (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left f (Nat.le_succ _)))) )

end Ssc.D1.VisitParameters


