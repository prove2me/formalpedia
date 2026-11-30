-- Prove2me | Definitions.hex_b0.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGood
-- name    : Formalism_SharpRestriction_LevelLetterCocycles_TwGood
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T05:15:32.641147+00:00
-- url     : https://prove2.me/theorems/b0611194-969d-44b1-8df9-29afd7cccf17
-- title:
--   Tw Good
-- statement:
--   Definitions and structural lemmas for Tw Good, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/TwGood.lean

import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_21.hex_f1.Def_Formalism_LocalRingCardinality_DataNChTie
import Definitions.hex_6c.hex_68.Def_Formalism_SharpRestriction_LevelLetterCocycles_IntegralHeckeForms
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.IntegralHeckeForms
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions
open scoped TensorProduct
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂}
  {X : NTw D.R D.host D.what₂ D.LL0 N} (Y : NExp D.R D.host D.what₂ D.LL0 N X)
def DatOk (i : X.Tw) (j : ℕ) (b : Bool) (a : Y.Dat i j b) : Prop :=
  (∀ u : Y.U, Y.actG i j b u (Y.th i j b a) =
    ((Y.psiU i b u : (FractionRing (X.O i))ˣ) : FractionRing (X.O i)) • Y.th i j b a) ∧
  (∃ c : ℕ, ∀ Q M, (∀ P ∈ Q, Formalism.BasicNotions.IsSplitPl D.host P) → ClsQ (D := D) Q →
    Disjoint Q (X.S0 i) → Disjoint Q (Y.lev i j b a) →
    ((X.l i : X.O i) ^ c) • Y.thU i j b Q M a ∈ LinearMap.range ((Mall Y i j b).subtype.rTensor _)) ∧
  (∀ k Q (ψ : G D.host.E N.Om →* (X.Ok i k)ˣ), TwOK i k Q ψ → UnrG ψ →
    Y.thPsi i j b k Q ψ a ⊆
      ((((Fm0 Y i j b).restrictScalars (X.O i)).baseChange (X.Ok i k) :
        Submodule (X.Ok i k) (X.Ok i k ⊗[X.O i] Y.Fm i j b)) : Set (X.Ok i k ⊗[X.O i] Y.Fm i j b))) ∧
  (∀ k Q (ψ : G D.host.E N.Om →* (X.Ok i k)ˣ), TwOK i k Q ψ →
    Y.thPsi i j b k Q ψ a ⊆
      (((Y.MtLat i j b k Q ψ).map (Y.thP i j b k Q ψ) :
        Submodule (X.Ok i k) (X.Ok i k ⊗[X.O i] Y.Fm i j b)) : Set (X.Ok i k ⊗[X.O i] Y.Fm i j b)))
variable {Y}
def ExpDat.Max (E : ExpDat Y) : Prop :=
  ∀ i, ∀ j ∈ Finset.Icc 1 D.R.m, ∀ b (a : Y.Dat i j b), DatOk Y i j b a → a ∈ E.Dat0 i j b
variable (Y)
def ExpDat.all : ExpDat Y where
  Dat0 i j b := {a | DatOk Y i j b a}
  theta_base_equivariant _ _ _ _ ha := ha.1
variable {Y}
end Formalism.MainNotions.IntegralHeckeForms
namespace Formalism.MainNotions
open NumberField Formalism.BasicNotions
def TwistedAt (D : D7) (w : D.what₂.places.Pl) : Prop := D.what₂.muAt w ≠ D.what₂.mu0
structure TwIn (D : D7) where
  E : IntegralHeckeForms.XD D
  N0 : D.ntw.Tw → ℕ
  S : ∀ (i : D.ntw.Tw) (j : ℕ) (b : Bool), Finset (D.nexp.Dat i j b)
def TwIn.Sg {D : D7} (I : TwIn D) (i : D.ntw.Tw) (j : ℕ) (b : Bool) : Set (D.nexp.Dat i j b) :=
  IntegralHeckeForms.SgJ D.nexp I.E i j b
def TwIn.Ok {D : D7} (I : TwIn D) (i : D.ntw.Tw) : Prop :=
  (∀ j ∈ Finset.Icc 1 D.R.m, ∀ b : Bool, IntegralHeckeForms.FullRk D.nexp I.E i j b (I.Sg i j b)) ∧
  (∀ j ∈ Finset.Icc 1 D.R.m, ∀ b : Bool, IntegralHeckeForms.BasisOf D.nexp i j b (I.Sg i j b) (I.S i j b))
def twEps (D : D7) (i : D.ntw.Tw) : ℝ := ((D.ntw.l i : ℝ) ^ 2)⁻¹
def rPrAv (D : D7) : ℕ :=
  sInf {p : ℕ | p.Prime ∧
    ¬ p ∣ LevelStarExponents.condE D * (D.host.pde - 1) * (D.host.pde' - 1) * Ideal.absNorm D.host.ccK}
def q0Av (D : D7) : ℕ := sInf {p : ℕ | p.Prime ∧ p % (rPrAv D * LevelStarExponents.condE D) = 1 ∧ ¬ p ∣ Ideal.absNorm D.host.ccK}
def avPrimes (D : D7) : Finset ℕ :=
  letI := D.wordFin
  ((insert 3 (insert 5 (insert (D.host.g 0) (insert (D.host.g 1) (insert D.host.pde (insert D.host.pde'
    (insert (q0Av D) (Finset.univ.image fun u => (D.mem u).A.T)))))))) ∪
    (Ideal.absNorm D.host.ccK).primeFactors).filter (· ≠ 0)
def AvSet (D : D7) : Set (PlE D.host) := ⋃ p ∈ avPrimes D, placesOver D.host.E p
theorem placesOver_finite_av (E : Type) [Field E] [NumberField E] (p : ℕ) (hp : p ≠ 0) :
    (placesOver E p).Finite := by
  have hI : (Ideal.span {((p : ℕ) : 𝓞 E)} : Ideal (𝓞 E)) ≠ 0 := by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
    exact_mod_cast hp
  refine (Ideal.finite_factors hI).subset ?_
  intro v hv
  show v.asIdeal ∣ _
  rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
  exact hv
theorem avSet_finite (D : D7) : (AvSet D).Finite := by
  unfold AvSet
  exact Set.Finite.biUnion (Finset.finite_toSet _) fun p hp =>
    placesOver_finite_av _ p (Finset.mem_filter.mp hp).2
def AvRec (D : D7) : Finset (PlE D.host) := (avSet_finite D).toFinset
open Classical in

def TwGoodOne (D : D7) (I : TwIn D) (i : D.ntw.Tw) (b : Bool) (Q : Finset (PlE D.host)) (k' : ℕ)
    (ψ : D.ntw.RCG i Q →* (D.ntw.Ok i k')ˣ) : Prop :=
  IntegralHeckeForms.GoodTw D.nexp (BlochKatoReduction.bk0 D) I.E I.N0 i (twEps D i) (I.S i) (AvRec D) Q k' (BlochKatoReduction.Gen.psiAt b ψ)
def TwGoodAt (D : D7) (C : NChoice D) (I : TwIn D) : Prop :=
  ∀ w, D.what₂.muAt w ≠ D.what₂.mu0 →
    I.Ok (C.twI w) ∧ TwGoodOne D I (C.twI w) (C.sd w) (C.Q w) (C.k' w) (C.psi' w)
abbrev TwPack (D : D7) : Type :=
  Σ (i : D.ntw.Tw) (Q : Finset (PlE D.host)) (k' : ℕ), D.ntw.RCG i Q →* (D.ntw.Ok i k')ˣ
def twPack (D : D7) (i : D.ntw.Tw) (b : Bool) (Q : Finset (PlE D.host)) (k' : ℕ)
    (ψ : D.ntw.RCG i Q →* (D.ntw.Ok i k')ˣ) : TwPack D :=
  ⟨i, Q, k', BlochKatoReduction.Gen.psiAt b ψ⟩
def NChoicePack {D : D7} (C : NChoice D) (w : D.what₂.places.Pl) : TwPack D :=
  twPack D (C.twI w) (C.sd w) (C.Q w) (C.k' w) (C.psi' w)
def TwConjAt (D : D7) (C : NChoice D) : Prop :=
  ∀ w, D.what₂.muAt w ≠ D.what₂.mu0 →
    NChoicePack C (D.what₂.places.conj w) = NChoicePack C w ∧
      (D.what₂.places.conj w ≠ w → C.sd (D.what₂.places.conj w) = !C.sd w)
def TwGoodE {eps : ℝ} (Fm : FamP eps) (E : ∀ x, Fm.x1 < x → ∀ i : Fm.Ix x, IntegralHeckeForms.XD (Fm.D x i)) : Prop :=
  ∃ x0 : ℝ, ∀ x ≥ x0, ∀ (hx : Fm.x1 < x) (i : Fm.Ix x),
    TwConjAt (Fm.D x i) (Fm.ex x hx i).nch ∧
      ∃ (N0 : (Fm.D x i).ntw.Tw → ℕ) (S : ∀ (i' : (Fm.D x i).ntw.Tw) (j : ℕ) (b : Bool), Finset ((Fm.D x i).nexp.Dat i' j b)),
        TwGoodAt (Fm.D x i) (Fm.ex x hx i).nch ⟨E x hx i, N0, S⟩
def twEOf {D : D7} (T : ThData D) : IntegralHeckeForms.XD D := ⟨T.xd0, T.thetaBase_invariant_action⟩
def twE {eps : ℝ} (Fm : FamP eps) (x : ℝ) (hx : Fm.x1 < x) (i : Fm.Ix x) : IntegralHeckeForms.XD (Fm.D x i) := twEOf (Fm.ex x hx i).xd
def TwGood {eps : ℝ} (Fm : FamP eps) : Prop := TwGoodE Fm (twE Fm)
end Formalism.MainNotions
end


