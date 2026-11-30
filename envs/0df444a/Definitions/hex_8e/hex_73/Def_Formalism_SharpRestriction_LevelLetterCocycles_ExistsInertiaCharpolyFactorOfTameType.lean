-- Prove2me | Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
-- name    : Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T13:50:32.726039+00:00
-- url     : https://prove2.me/theorems/8e736b82-7d53-5f06-9a9d-2d0ecbcf1d2c
-- title:
--   Exists Inertia Charpoly Factor Of Tame Type
-- statement:
--   Definitions and structural lemmas for Exists Inertia Charpoly Factor Of Tame Type, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ExistsInertiaCharpolyFactorOfTameType.lean

import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_53.hex_f9.Def_Formalism_PadicSubsetSums_StableGradedCounts_CardLtAddCardGtAddCardEq
import Definitions.hex_88.hex_4f.Def_Formalism_PadicSubsetSums_StableGradedCounts_ContinuousCoeffCharpolyRev
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.SumRepresentations
open Formalism.BasicNotions Formalism.ConjugateSelfDual Formalism.MainNotions.N Polynomial NumberField IsDedekindDomain ReciprocityTheory.Gal Topology
section BN
variable {Γ : Type} [Group Γ] {k : Type} [Field k] {a : ℕ}
end BN
section G1
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂)
def Cheb : Prop :=
  ∀ Sg : Set (PlE H), Sg.Finite →
    closure {σ : G H.E N.Om | ∃ w ∉ Sg, IsSplitPl H w ∧ ∃ B : ValuationSubring N.Om,
      IsPlaceOver (F := H.E) B w ∧ IsFrob (F := H.E) B (normV w) σ} = Set.univ
end G1
section SS
variable {Γ : Type} [Group Γ] {a : ℕ}
variable {K L : Type} [Field K] [Field L] [Algebra K L]
end SS
section Cont
end Cont
section Main
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂) (A : NAut N)
end Main
section C42
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂) (A : NAut N)
namespace At
def TieLab : Prop :=
  (∀ (k : Fin 2) (v : N.PlG k) (a : A.LP (A.plGw k v)) (s : ℝ),
    A.items₂ k (A.plGw k v) (A.lpTw a s) = A.items₂ k (A.plGw k v) a) ∧
  ∀ (k : Fin 2) (v : N.PlG k) (a : A.LP (A.plGw k v)), (A.items₂ k (A.plGw k v) a).natDegree ≤ A.lpDim a
end At
namespace At
def ReducedParameterProposition (i : N.Loc) : Prop :=
  ∀ σ, what₂.isot (N.j i) σ ≠ ⊥ →
    ((∃ lam : ℝ, 0 < lam ∧ ∀ f ∈ what₂.isot (N.j i) σ,
        what₂.thetaP (N.mu i) (N.j i) (what₂.thetaT (N.mu i) (N.j i) f) = (lam : ℂ) • f) ∧
      ∃ P, thetaOf N A i σ P) ∧
    (∃ Sig, HasParamW N A i σ Sig ∧
      ∀ P, thetaOf N A i σ P → IsBCV N A i P (twistIso N A (Sig ++ [muPart N A i]) A.etaTinv))
end At
end C42
section Del
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂)
end Del
section G5c
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂) {i : N.Loc}
  (r : N.X i → (GE N →* GL (Fin R.nV) (N.O i))) {ρ : N.X i → (GE N →* GL (Fin R.r) (N.O i))}
  {π : N.X i} {S : IdempotentChoiceData N i}
end G5c
section Quad
end Quad
section G5c
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂) {i : N.Loc}
  (r : N.X i → (GE N →* GL (Fin R.nV) (N.O i))) {ρ : N.X i → (GE N →* GL (Fin R.r) (N.O i))}
  {π : N.X i} {S : IdempotentChoiceData N i}
def SplitI (w : PlE H) (x : N.X i) : Prop :=
  ∃ Pm : GL (Fin R.nV) (Kf N i), ∀ γ ∈ Ine (F := H.E) (N.plOm.1 w),
    ((Pm⁻¹ * mapRep (algebraMap (N.O i) (Kf N i)) (r x) γ * Pm : GL _ _) :
      Matrix (Fin R.nV) (Fin R.nV) (Kf N i)) =
    Matrix.diagonal (fun k : Fin R.nV => if (k : ℕ) < R.r then 1 else algebraMap (N.O i) (Kf N i) (chi1 N i γ))
end G5c
section G5c
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂) {i : N.Loc}
  (r : N.X i → (GE N →* GL (Fin R.nV) (N.O i))) {ρ : N.X i → (GE N →* GL (Fin R.r) (N.O i))}
  {π : N.X i} {S : IdempotentChoiceData N i}
end G5c
section Cont
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂) (A : NAut N) (i : N.Loc)
end Cont
section G5b
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂) {i : N.Loc}
  (r : N.X i → (G H.E N.Om →* GL (Fin R.nV) (N.O i)))
def At.LGCat (A : NAut N) (w : PlE H) : Prop :=
  ∀ x, ∃ P, A.ptV i P = some x ∧
    A.wdOf i (mapRep (iotaOQ N A i) (r x)) w = A.lpTw (A.locV i P w) ((1 - (R.nV : ℝ)) / 2)
end G5b
section Maschke
variable {Γ : Type} [Group Γ] {k : Type} [Field k] {a : ℕ}
def diagHom (k : Type) [Field k] (r n : ℕ) : kˣ →* GL (Fin n) k :=
  (Units.map (Matrix.diagonalRingHom (Fin n) k).toMonoidHom).comp
    ((MulEquiv.piUnits (M := fun _ : Fin n => k)).symm.toMonoidHom.comp
      (MonoidHom.pi fun j : Fin n => if (j : ℕ) < r then (1 : kˣ →* kˣ) else MonoidHom.id kˣ))
end Maschke
section G5a
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂) {i : N.Loc}
  (r : N.X i → (G H.E N.Om →* GL (Fin R.nV) (N.O i)))
end G5a
section H0
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂) {i : N.Loc}
def At.HOneTwoZero (i : N.Loc) (w : PlE H)
    (ρ : Representation (IsLocalRing.ResidueField (N.O i)) (G H.E N.Om)
      (Fin R.r → IsLocalRing.ResidueField (N.O i))) : Prop :=
  letI : TopologicalSpace (IsLocalRing.ResidueField (N.O i)) := ⊥
  haveI : DiscreteTopology (IsLocalRing.ResidueField (N.O i)) := ⟨rfl⟩
  Subsingleton (H1 (ρ.comp (Dec (F := H.E) (N.plOm.1 w)).subtype)) ∧
  Subsingleton (H2 (ρ.comp (Dec (F := H.E) (N.plOm.1 w)).subtype))
end H0
section Lin
end Lin
section Z
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂) (A : NAut N)
namespace At
def ReducedMultiplicityStatement (i : N.Loc) : Prop :=
  HG N A i →
    (∀ x ∈ ZgoodN N A i, ∀ Sig, HasParamX N A i x Sig →
      (MjSig N A i Sig).map (what₂.thetaT (N.mu i) (N.j i)) = eigC N A i x) ∧
    (goodPartM N A i).map (what₂.thetaT (N.mu i) (N.j i)) = ⨆ x ∈ ZgoodN N A i, eigC N A i x
end At
end Z
def ReducedMultiplicityStatement (D : D7) : Prop := ∀ i, At.ReducedMultiplicityStatement D.nd D.naut i
namespace At
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂) (A : NAut N)
def ReducedAutomorphicNoBrauerNesbitt : Prop :=
  (∀ Pa Pa' : List (Part A.CG), (∀ p ∈ Pa, 1 ≤ p.a ∧ p.d = 1) → (∀ p ∈ Pa', 1 ≤ p.a ∧ p.d = 1) →
    (∀ᶠ w in Filter.cofinite, isoLoc N A Pa w = isoLoc N A Pa' w) → Pa.Perm Pa') ∧
  (∀ Pa Pa' : List (Part A.CG), (∀ p ∈ Pa, 1 ≤ p.a ∧ 1 ≤ p.d ∧ A.csd p.π) →
    (∀ p ∈ Pa', 1 ≤ p.a ∧ 1 ≤ p.d ∧ A.csd p.π) →
    (∀ᶠ w in Filter.cofinite, isoLoc N A Pa w = isoLoc N A Pa' w) → Pa.Perm Pa') ∧
  Cheb N
def G3a (i : N.Loc) (r : N.X i → (G H.E N.Om →* GL (Fin R.nV) (N.O i))) : Prop :=
  ∃ (K' : Type) (_ : Field K') (_ : Algebra (Kf N i) K') (_ : FiniteDimensional (Kf N i) K'),
    ∀ x, (∀ W, IsIrrSub (mapRep ((algebraMap (Kf N i) K').comp (algebraMap (N.O i) (Kf N i))) (r x)) W →
        AbsIrrSub (mapRep ((algebraMap (Kf N i) K').comp (algebraMap (N.O i) (Kf N i))) (r x)) W) ∧
      ∀ W₁ W₂, IsIrrSub (mapRep ((algebraMap (Kf N i) K').comp (algebraMap (N.O i) (Kf N i))) (r x)) W₁ →
        IsIrrSub (mapRep ((algebraMap (Kf N i) K').comp (algebraMap (N.O i) (Kf N i))) (r x)) W₂ →
        W₁ ⊓ W₂ = ⊥ →
        ¬ IsoSub (mapRep ((algebraMap (Kf N i) K').comp (algebraMap (N.O i) (Kf N i))) (r x)) W₁ W₂
def ReducedFamilyProposition (i : N.Loc) : Prop :=
  (∃ rq : N.X i → (G H.E N.Om →* GL (Fin R.nV) (Qbar (N.l i))), ∀ x, IsHeckeGaloisQ N A i x (rq x)) ∧
  (∀ P P' : A.AV i, A.ptV i P ≠ none → A.ptV i P = A.ptV i P' →
    (∀ Pa Pa', IsBCV N A i P Pa → IsBCV N A i P' Pa' → Pa.Perm Pa') ∧
    ∀ w, w ∉ N.S i → w ∉ N.Q i →
      (IsSplitPl H w → A.locV i P w = A.locV i P' w) ∧
      (¬ IsSplitPl H w → ubc R.nV (A.satV i P w) = ubc R.nV (A.satV i P' w))) ∧
  ∀ r, GoodR N i r → G2 N A i r ∧ G3a N i r ∧ G4 N i r
def ReducedGaloisClause (i : N.Loc) : Prop :=
  HG N A i → ∀ r, GoodR N i r → ∀ w : PlE H, (w ∈ N.S i ∨ w ∈ N.Q i) →
    w ∉ placesOver H.E (N.l i) →
    ((w ∈ N.Q i ∨ w ∈ placesOver H.E H.pde ∨ (N.l i = H.pde ∧ w ∈ placesOver H.E H.pde')) → ∀ x,
      SplitI N r w x) ∧
    ((∃ k, w ∈ placesOver H.E (H.g k)) → w ∈ N.S i →
      ∃ Pp : Polynomial (N.T i),
        IsUnit (Pp.eval (algebraMap (N.O i) (N.T i) (chi1 N i (N.gam0 i w)))) ∧
        ∀ x, ∀ γ ∈ Ine (F := H.E) (N.plOm.1 w),
          Polynomial.aeval ((r x (N.gam0 i w) : GL _ _) : Matrix (Fin R.nV) (Fin R.nV) (N.O i))
              (Pp.map ((Pi.evalRingHom (fun _ : N.X i => N.O i) x).comp (N.T i).val.toRingHom)) *
            (((r x γ : GL _ _) : Matrix (Fin R.nV) (Fin R.nV) (N.O i)) - chi1 N i γ • 1) = 0) ∧
    (w ∈ N.S i →
      ∀ rb, IsRhoBar N i rb → ∀ e : ℤ, HStarZero N i w (Formalism.MainNotions.N.twistRep (Formalism.MainNotions.N.glRep rb) (chiEpsBar N i e)))
def SufficientGaloisClause (i : N.Loc) : Prop :=
  HG N A i → ∀ r, GoodR N i r → ∀ w : PlE H, (w ∈ N.S i ∨ w ∈ N.Q i) →
    LGCat N r A w ∧
    (w ∈ N.S i → (∃ rb, IsRhoBar N i rb) ∧ ∀ rb, IsRhoBar N i rb →
      ¬ (((rb (N.gam0 i w) : GL _ _) : Matrix (Fin R.r) (Fin R.r) _).charpoly).IsRoot
        (IsLocalRing.residue (N.O i) (chi1 N i (N.gam0 i w))) ∧
      ∀ e : ℤ, HOneTwoZero N i w (Formalism.MainNotions.N.twistRep (Formalism.MainNotions.N.glRep rb) (chiEpsBar N i e)))
end At
def ReducedAutomorphicHypotheses (D : D7) : Prop := At.ReducedAutomorphicNoBrauerNesbitt D.nd D.naut
def tieLab (D : D7) : Prop := At.TieLab D.nd D.naut
def ReducedFamilyProposition (D : D7) : Prop := ∀ i, At.ReducedFamilyProposition D.nd D.naut i
def ReducedParameterProposition (D : D7) : Prop := ∀ i, At.ReducedParameterProposition D.nd D.naut i
def ReducedGaloisClause (D : D7) : Prop := ∀ i, At.ReducedGaloisClause D.nd D.naut i
def SufficientGaloisClause (D : D7) : Prop := ∀ i, At.SufficientGaloisClause D.nd D.naut i
end Formalism.MainNotions.SumRepresentations


