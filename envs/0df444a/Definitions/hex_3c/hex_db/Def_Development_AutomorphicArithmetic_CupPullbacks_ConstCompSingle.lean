-- Prove2me | Definitions.hex_3c.hex_db.Def_Development_AutomorphicArithmetic_CupPullbacks_ConstCompSingle
-- name    : Development_AutomorphicArithmetic_CupPullbacks_ConstCompSingle
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T19:29:54.478375+00:00
-- url     : https://prove2.me/theorems/3cdbb9a6-787b-5cd8-a95b-17f6d0542762
-- title:
--   Const Comp Single
-- statement:
--   Definitions and structural lemmas for Const Comp Single, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CupPullbacks/ConstCompSingle.lean

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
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
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
namespace UpperTheory.Pbf
theorem const_comp_single {A B : Type} [Monoid A] [Monoid B] (G : SingleObj A ⥤ SingleObj B) (J : Type) [Category J] :
    (Functor.const J).obj (SingleObj.star A) ⋙ G = (Functor.const J).obj (SingleObj.star B) :=
  CategoryTheory.Functor.ext (fun _ => rfl) (fun a b h => by simp)
def triv (E : Spc) (N : ℕ) : E ⟶ ofCat (glCat N) where
  app k :=
    { app := fun T => TypeCat.ofHom fun _ =>
        (show Fin (k.unop.len + 1) ⥤ SingleObj (GL (Fin N) Γ(T.unop, ⊤)) from (Functor.const _).obj (SingleObj.star _))
      naturality := fun T T' f => by
        ext x
        exact (const_comp_single ((glCat N).map (Scheme.Γ.map f)).toFunctor _).symm }
  naturality m n f := by
    ext T x
    rfl
def LH (q : ℕ) {X E : Spc} (π : X ⟶ E) {m : ℕ} (d e : Fin m → ℤ) (c : ∀ j, Ht q X (d j) (e j)) : Prop :=
  ∀ n i : ℤ, Function.Bijective fun a : ∀ j, Ht q E (n - d j) (i - e j) =>
    ∑ j, ((cup q (pull _ π _ _ (a j)) (c j)).cast (by ring) (by ring) : Ht q X n i)
def PBF (q : ℕ) (E : Spc) (N : ℕ) : Prop :=
  LH q (pullback.fst (triv E N) (PGL.pr N)) (fun j : Fin N => 2 * (((j : ℕ) : ℤ))) (fun j : Fin N => ((j : ℕ) : ℤ))
    (fun j => cpow q (c1 q (pullback.snd (triv E N) (PGL.pr N) ≫ PGL.line N)) j)
def IsMVd {R : Type} [CommRing R] {U V E : Spc} (f : U ⟶ E) (g : V ⟶ E) (F : Shv R) (n : ℤ)
    (c : H R (pullback f g) F n) (x : H R E F (n + 1)) : Prop :=
  ∃ (γ : Cocycle ((chains R).obj (pullback f g)) (res R F) n) (ζ : Cocycle ((chains R).obj E) (res R F) (n + 1))
    (α : Cochain ((chains R).obj U) (res R F) n) (β : Cochain ((chains R).obj V) (res R F) n),
    CohomologyClass.mk γ = c ∧ CohomologyClass.mk ζ = x ∧
    (Cochain.ofHom ((chains R).map (pullback.fst f g))).comp α (zero_add n) -
      (Cochain.ofHom ((chains R).map (pullback.snd f g))).comp β (zero_add n) = γ.1 ∧
    δ n (n + 1) α = (Cochain.ofHom ((chains R).map f)).comp ζ.1 (zero_add (n + 1)) ∧
    δ n (n + 1) β = (Cochain.ofHom ((chains R).map g)).comp ζ.1 (zero_add (n + 1))
abbrev LqR (q : ℕ) : Type := LaurentPolynomial (Localization.Away (q : ℤ))
abbrev Gq (q : ℕ) : Scheme.{0} := Spec (CommRingCat.of (LqR q))
abbrev A1 : Scheme.{0} := Spec (CommRingCat.of (Polynomial ℤ))
def tR (q : ℕ) : (LqR q)ˣ :=
  ⟨LaurentPolynomial.T 1, LaurentPolynomial.T (-1), by rw [← LaurentPolynomial.T_add]; simp,
    by rw [← LaurentPolynomial.T_add]; simp⟩
def tq (q : ℕ) : (Γ(Gq q, ⊤))ˣ :=
  Units.map (Scheme.ΓSpecIso (CommRingCat.of (LqR q))).inv.hom.toMonoidHom (tR q)
def kappa (q : ℕ) : Ht q (sch.obj (Gq q)) 1 1 := kum q (tq q)
def IsTrivBy {X : Spc} (L : X ⟶ ofCat (glCat 1)) (w : ∀ T : Scheme.{0}, Sx X 0 T → (Γ(T, ⊤))ˣ) : Prop :=
  (∀ {T' T : Scheme.{0}} (g : T' ⟶ T) (x : Sx X 0 T), w T' (x.res g) = Units.map g.appTop.hom.toMonoidHom (w T x)) ∧
  ∀ (T : Scheme.{0}) (x : Sx X 1 T), lineUnit L x * w T (x.face 0) = w T (x.face 1)
end UpperTheory.Pbf
end


