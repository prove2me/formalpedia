-- Prove2me | Definitions.hex_59.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TranslDiffEq
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_TranslDiffEq
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T09:56:34.730881+00:00
-- url     : https://prove2.me/theorems/59c21bb9-0767-597a-a8aa-b2bc3bef2314
-- title:
--   Transl Diff Eq
-- statement:
--   Definitions and structural lemmas for Transl Diff Eq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/TranslDiffEq.lean

import Mathlib
import Definitions.hex_f5.hex_30.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ToFirst
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Theorems.hex_3d.hex_68.Thm_GlobalTheory_CompanionTheory_Ar_Conj_IsMapOf_trans

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1 GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.Coc
section Thick
variable {X0 : Scheme.{0}} (G : Over X0) {k : Type} [Field k] (x : Sp k ⟶ X0)
abbrev Tm (m : ℕ) : Over X0 := overAt x (Jet k Unit m)
abbrev Ym (m : ℕ) : Scheme.{0} := (Tm x m ⊗ G).left
def prZ (m : ℕ) : Ym G x m ⟶ pullback G.hom x :=
  pullback.lift (snd (Tm x m) G).left ((fst (Tm x m) G).left ≫ spMap (algebraMap k (Jet k Unit m))) (by
    have h₁ := Over.w (snd (Tm x m) G)
    have h₂ := Over.w (fst (Tm x m) G)
    rw [h₁, Category.assoc]
    exact h₂.symm)
abbrev FinalForm : Over X0 := Over.mk (pullback.snd G.hom x ≫ x)
def secZ (m : ℕ) : pullback G.hom x ⟶ Ym G x m :=
  (lift (Over.homMk (pullback.snd G.hom x ≫ spMap ((jetAug : Jet k Unit m →ₐ[k] k) : Jet k Unit m →+* k)) (by
      dsimp
      rw [Category.assoc, ← Category.assoc (spMap _), spMap_comp_alg]
      simp [spMap]) : FinalForm G x ⟶ Tm x m)
    (Over.homMk (pullback.fst G.hom x) pullback.condition : FinalForm G x ⟶ G)).left
def dlt (m : ℕ) : Γ(Ym G x m, ⊤) :=
  ((fst (Tm x m) G).left.appTop).hom (toΓ _ (Ideal.Quotient.mk _ (MvPolynomial.X ())))
def dltOn (m : ℕ) (V : (Ym G x m).Opens) : Γ(Ym G x m, V) :=
  ((Ym G x m).presheaf.map (homOfLE (le_top : V ≤ ⊤)).op).hom (dlt G x m)
def trY (p : ℕ) (hp : 1 ≤ p) : Ym G x 1 ⟶ Ym G x p := (homAt x (toFirst k p hp) ▷ G).left
def pb (m : ℕ) : Ym G x m ⟶ G.left := (snd (Tm x m) G).left
def pa [GrpObj G] {m : ℕ} (y : Tm x m ⟶ G) : Ym G x m ⟶ G.left :=
  (lift (fst (Tm x m) G ≫ y) (snd (Tm x m) G) ≫ μ[G]).left
end Thick
section Ring
variable {k : Type} [Field k] (B : Type) [CommRing B] [Algebra k B] (p : ℕ)
def dQ : Jet B Unit p := Ideal.Quotient.mk _ (MvPolynomial.X ())
theorem dQ_pow : dQ B p ^ (p + 1) = 0 := by
  rw [dQ, ← map_pow]
  exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.pow_mem_pow (X_mem_orig _) _)
def inL : Jet k Unit p →ₐ[k] Jet B Unit p :=
  liftJet (MvPolynomial.aeval fun _ => dQ B p) (by
    have : Ideal.span (Set.range fun i : Unit =>
        (MvPolynomial.aeval (R := k) fun _ => dQ B p) (MvPolynomial.X i : MvPolynomial Unit k)) =
        Ideal.span {dQ B p} := by
      congr 1
      ext a
      simp
    rw [this, Ideal.span_singleton_pow, dQ_pow]
    simp)
def inR : B →ₐ[k] Jet B Unit p := IsScalarTower.toAlgHom k B (Jet B Unit p)
end Ring
section Test
variable {X0 : Scheme.{0}} (G : Over X0) [GrpObj G] {k : Type} [Field k] (x : Sp k ⟶ X0)
variable {B : Type} [CommRing B] [Algebra k B]
def xkZ (z : overAt x B ⟶ G) : Sp B ⟶ pullback G.hom x :=
  pullback.lift z.left (spMap (algebraMap k B)) (Over.w z)
def rQ (p : ℕ) (z : overAt x B ⟶ G) : Sp (Jet B Unit p) ⟶ Ym G x p :=
  (lift (homAt x (inL (k := k) B p)) (homAt x (inR (k := k) B p) ≫ z) : overAt x (Jet B Unit p) ⟶ Tm x p ⊗ G).left
end Test
section Ser
variable {k : Type} [CommRing k] {d : ℕ}
def dSer (g : Germ.PS k 2 d) (u : Fin d → k) : MvPowerSeries (Fin 1 × Fin d) k :=
  ∑ i, MvPowerSeries.C (u i) * Germ.ev (n := 1) ![0, Germ.pt k d 0] (MvPowerSeries.pderiv k ((0 : Fin 2), i) g)
end Ser
end GlobalTheory.CompanionTheory.Ar.Coc
namespace GlobalTheory.CompanionTheory.Ar.Coc
section
variable {X0 : Scheme.{0}} (G : Over X0) {k : Type} [Field k] (x : Sp k ⟶ X0)
@[reassoc (attr := simp)]
theorem prZ_fst (m : ℕ) : prZ G x m ≫ pullback.fst G.hom x = pb G x m := pullback.lift_fst _ _ _
@[reassoc (attr := simp)]
theorem prZ_snd (m : ℕ) : prZ G x m ≫ pullback.snd G.hom x =
    (fst (Tm x m) G).left ≫ spMap (algebraMap k (Jet k Unit m)) := pullback.lift_snd _ _ _
end
end GlobalTheory.CompanionTheory.Ar.Coc
namespace GlobalTheory.CompanionTheory.Ar.Coc
section
variable {X0 : Scheme.{0}} (G : Over X0) {k : Type} [Field k] (x : Sp k ⟶ X0)
variable [GrpObj G]
end
end GlobalTheory.CompanionTheory.Ar.Coc
namespace GlobalTheory.CompanionTheory.Ar.Coc
section
variable {X0 : Scheme.{0}} (G : Over X0) [GrpObj G] {k : Type} [Field k] (x : Sp k ⟶ X0)
@[reassoc (attr := simp)]
theorem xkZ_fst {B : Type} [CommRing B] [Algebra k B] (z : overAt x B ⟶ G) :
    xkZ G x z ≫ pullback.fst G.hom x = z.left := pullback.lift_fst _ _ _
@[reassoc (attr := simp)]
theorem xkZ_snd {B : Type} [CommRing B] [Algebra k B] (z : overAt x B ⟶ G) :
    xkZ G x z ≫ pullback.snd G.hom x = spMap (algebraMap k B) := pullback.lift_snd _ _ _
end
end GlobalTheory.CompanionTheory.Ar.Coc
namespace GlobalTheory.CompanionTheory.Ar.Coc
section
variable {k : Type} [Field k] {d : ℕ}
theorem dQ_span_pow (B : Type) [CommRing B] (p : ℕ) : Ideal.span {dQ B p} ^ (p + 1) = ⊥ := by
  rw [Ideal.span_singleton_pow, dQ_pow]
  simp
theorem mkX_span_pow (m : ℕ) :
    Ideal.span (Set.range fun q : Fin 1 × Fin d => (Ideal.Quotient.mk (orig k (Fin 1 × Fin d) ^ (m + 1)) (MvPolynomial.X q))) ^ (m + 1) = ⊥ := by
  have := map_orig_pow (R := k) (Ideal.Quotient.mk (orig k (Fin 1 × Fin d) ^ (m + 1))) (m + 1)
  rw [← this, Ideal.map_quotient_self]
def jq (w : Fin d → k) (p m : ℕ) :
    Jet k (Fin 2 × Fin d) (p + m + 1) →ₐ[k] Jet (Jet k (Fin 1 × Fin d) m) Unit p :=
  liftJet (MvPolynomial.aeval fun q : Fin 2 × Fin d =>
    if q.1 = 0 then algebraMap k _ (w q.2) * dQ (Jet k (Fin 1 × Fin d) m) p
    else inR (k := k) (Jet k (Fin 1 × Fin d) m) p (Ideal.Quotient.mk _ (MvPolynomial.X ((0 : Fin 1), q.2)))) (by
    set B := Jet k (Fin 1 × Fin d) m
    set J₁ : Ideal (Jet B Unit p) := Ideal.span {dQ B p}
    set J₂ : Ideal (Jet B Unit p) := Ideal.map (inR (k := k) B p : B →+* Jet B Unit p)
      (Ideal.span (Set.range fun q : Fin 1 × Fin d => (Ideal.Quotient.mk (orig k (Fin 1 × Fin d) ^ (m + 1)) (MvPolynomial.X q))))
    have h₁ : J₁ ^ (p + 1) = ⊥ := dQ_span_pow B p
    have h₂ : J₂ ^ (m + 1) = ⊥ := by
      rw [← Ideal.map_pow, mkX_span_pow, Ideal.map_bot]
    have hle : Ideal.span (Set.range fun i : Fin 2 × Fin d => (MvPolynomial.aeval (R := k) fun q : Fin 2 × Fin d =>
        if q.1 = 0 then algebraMap k _ (w q.2) * dQ B p
        else inR (k := k) B p (Ideal.Quotient.mk _ (MvPolynomial.X ((0 : Fin 1), q.2)))) (MvPolynomial.X i)) ≤ J₁ ⊔ J₂ := by
      rw [Ideal.span_le]
      rintro _ ⟨q, rfl⟩
      simp only [MvPolynomial.aeval_X]
      split_ifs
      · exact Ideal.mem_sup_left (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _))
      · exact Ideal.mem_sup_right (Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨(0, q.2), rfl⟩))
    apply le_bot_iff.1
    refine (Ideal.pow_right_mono hle _).trans ?_
    have := Ideal.sup_pow_add_le_pow_sup_pow (I := J₁) (J := J₂) (n := p + 1) (m := m + 1)
    rw [h₁, h₂, bot_sup_eq] at this
    have e : p + m + 1 + 1 = p + 1 + (m + 1) := by omega
    rw [e]
    exact this)
end
end GlobalTheory.CompanionTheory.Ar.Coc
namespace GlobalTheory.CompanionTheory.Ar.Coc
end GlobalTheory.CompanionTheory.Ar.Coc


