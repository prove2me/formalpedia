-- Prove2me | Definitions.hex_2b.hex_11.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsForgetsFrames
-- name    : Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsForgetsFrames
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T10:53:21.17548+00:00
-- url     : https://prove2.me/theorems/2b118429-88a9-52a3-85ac-ce2ee041d1d4
-- title:
--   Exists Forgets Frames
-- statement:
--   Definitions and structural lemmas for Exists Forgets Frames, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsForgetsFrames.lean

import Mathlib
import Definitions.hex_9e.hex_25.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_FormsStable
import Definitions.hex_ac.hex_55.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PredMemGamRanks
import Definitions.hex_97.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelFunctionalDilatedClass
import Definitions.hex_90.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelPrimeDiamondPreservesComplexForms
import Definitions.hex_4b.hex_de.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_StandardRankOneLatticeOfLocal
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.LvT.StartTie
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms GlobalTheory.Mem.Col2 Matrix
section Values
variable {E K ι : Type} [Field E] [NumberField E] [StarRing E] [Field K] [NumberField K] [StarRing K] [Fintype ι] {n : ℕ}
  (S : GStep E K n) (emb : ι → E →+* K) (σ : K →+* ℂ)
def valAt (φ : S.Cl → Fr emb σ n → ℂ) (b : S.β) (d : S.D b) : Fr emb σ n → ℂ := S.trTo emb σ b d (φ (S.cl b d))
variable {S}
variable {S' : GStep E K n} {ST : Finset (HeightOneSpectrum (𝓞 E))} {A : TDat S ST} {A' : TDat S' ST} {T : ℕ}
end Values
section Points
variable {X : Fields} {n : ℕ} {ST SG Q Q' : Finset (HeightOneSpectrum (𝓞 X.E))}
variable {T : ℕ} {y : Ys X n} {β : Type} [Fintype β] [DecidableEq β] {Λ : β → LevFam X.E X.K n SG}
  {Θ : β → LevQFam X.E X.K n Q} {pref : DecoF X.E n ST SG Q → Prop}
end Points
section Start
variable {X : Fields} {n : ℕ} {ST SG Q Q' : Finset (HeightOneSpectrum (𝓞 X.E))} {T : ℕ}
  {y y' : Ys X n} {β β' : Type} {iβ : Fintype β} {jβ : DecidableEq β} {iβ' : Fintype β'} {jβ' : DecidableEq β'}
  {Λ : β → LevFam X.E X.K n SG} {Θ : β → LevQFam X.E X.K n Q} {pref : DecoF X.E n ST SG Q → Prop}
  {Λ' : β' → LevFam X.E X.K n SG} {Θ' : β' → LevQFam X.E X.K n Q'} {pref' : DecoF X.E n ST SG Q' → Prop}
  (σ : X.K →+* ℂ) (lam : X.Tau → DomWeight n)
def ForgetsFrames (e : ((stepY ST y β Λ Θ pref).Cl → Fr X.emb σ n → ℂ) ≃ₗ[ℂ]
    ((stepY ST y' β' Λ' Θ' pref').Cl → Fr X.emb σ n → ℂ)) : Prop :=
  ∀ φ ∈ (stepY ST y β Λ Θ pref).Fi X.emb σ lam, ∀ (b : β) (b' : β') (p : PtY ST SG Q y) (p' : PtY ST SG Q' y'),
    p.1.1.deco = p'.1.1.deco →
      valAt (stepY ST y' β' Λ' Θ' pref') X.emb σ (e φ) b' p' = valAt (stepY ST y β Λ Θ pref) X.emb σ φ b p
variable {σ lam} {e : ((stepY ST y β Λ Θ pref).Cl → Fr X.emb σ n → ℂ) ≃ₗ[ℂ]
    ((stepY ST y' β' Λ' Θ' pref').Cl → Fr X.emb σ n → ℂ)}
end Start
section Lattice
variable {D : D7} {u : D.what₂.Word} {X Y : Ch D u} {e : Fn X 0 ≃ₗ[ℂ] Fn Y 0} {eL : Vl X 0 ≃ₗ[D.what₂.LL] Vl Y 0}
end Lattice
section Chains
@[reducible] def fieldsOver (D : D7) (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [StarRing E]
    (emb : D.what₂.Tau → E →+* D.what₂.LL) : Fields where
  F := F
  E := E
  K := D.what₂.LL
  Tau := D.what₂.Tau
  deTau := Classical.decEq _
  emb := emb
@[reducible] def chOf (D : D7) (u : D.what₂.Word) {E : Type} [Field E] [NumberField E] [StarRing E]
    (emb : D.what₂.Tau → E →+* D.what₂.LL) {I : ChainIn E D.what₂.LL D.what₂.Tau D.R} {J : AtIn I} {Q : PerIn I}
    (Z : FmIn J D.what₂.places) (hI : I.Ok) (hJ : J.Ok) (hQ : Q.Ok) (l : J.Laws emb D.what₂.embLL (D.hcW u))
    (lf : FmLaws J Q emb D.what₂.embLL (D.hcW u) D.what₂.places hI hQ) (hO : Q.Over J) : Ch D u :=
  ⟨I.chain emb D.what₂.embLL hI (D.hcW u), J.atT emb D.what₂.embLL hI hJ (D.hcW u) l, Q.per emb D.what₂.embLL hI hQ (D.hcW u),
    forms J Q emb D.what₂.embLL (D.hcW u) Z hI hJ hQ l lf hO⟩
end Chains
section Inputs
variable {X : Fields} {Pr : Primes X} {R : Ranks}
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ}
  (mu : Tup X.F X.E X.K S) (cst : LocCst X (rowSG Pr sel mu)) (L : ChIdx X Pr R (QE sel (mu : Chr X.F X.E X.K)))
  (Tp : TopLev X Pr R (QE sel (mu : Chr X.F X.E X.K))) (u : Pr.Word)
@[reducible] def chainOn (rho : ∀ i, (stepAt sel mu cst L Tp u i).Cl → ℂ) (rho' : ∀ i, (stepAt sel mu cst L Tp u (i + 1)).Cl → ℂ)
    (jet : ∀ i, (stepAt sel mu cst L Tp u i).Cl → (stepAt sel mu cst L Tp u (i + 1)).Cl →
      (Pol ℂ X.Tau (R.N i) →ₗ[ℂ] Pol ℂ X.Tau (R.N (i + 1)))) (DG : ℕ) : ChainIn X.E X.K X.Tau R :=
  ⟨stepAt sel mu cst L Tp u, rho, rho', jet, DG⟩
@[reducible] def levelOn {rho rho' jet DG} (psi : ∀ P : Pr.vT u, AddChar (Res P.1) ℂ) (du : ℕ) (Ds Ga : ℝ) :
    AtIn (chainOn sel mu cst L Tp u rho rho' jet DG) :=
  ⟨Pr.T u, Pr.vT u, tdatAt sel mu cst L Tp u, psi, du, Ds, Ga⟩
def ForgetsAt {mu' : Tup X.F X.E X.K S} (cst' : LocCst X (rowSG Pr sel mu'))
    (L' : ChIdx X Pr R (QE sel (mu' : Chr X.F X.E X.K))) (Tp' : TopLev X Pr R (QE sel (mu' : Chr X.F X.E X.K)))
    (σ : X.K →+* ℂ) (lam : X.Tau → DomWeight (R.N 0))
    (e : ((stepAt sel mu cst L Tp u 0).Cl → Fr X.emb σ (R.N 0) → ℂ) ≃ₗ[ℂ]
      ((stepAt sel mu' cst' L' Tp' u 0).Cl → Fr X.emb σ (R.N 0) → ℂ)) : Prop :=
  ForgetsFrames σ lam e
variable {sel mu cst L} {Cr : Chars X Pr R.m} {G : ChGlob X R.m} {m2 : ℕ}
end Inputs
section Main
variable {D : D7} {u : D.what₂.Word} {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [StarRing E]
  {emb : D.what₂.Tau → E →+* D.what₂.LL} {Pr : Primes (fieldsOver D F E emb)} {u' : Pr.Word}
def SeesAs [Nonempty D.what₂.Tau] (Pr : Primes (fieldsOver D F E emb)) (u' : Pr.Word) (seen : D.what₂.places.Pl → Bool)
    (tau : D.what₂.places.Pl → (Pr.vT u' ≃ D.what₂.Tau)) : Prop :=
  ∀ w, D.what₂.places.resChar w = Pr.T u' → (seen w = true ↔ seenC Pr u' (D.plEq w)) ∧
    ∀ P : Pr.vT u', tau w P = tauOfC (X := fieldsOver D F E emb) (D.plEq w) P.1
variable {Cr : Chars (fieldsOver D F E emb) Pr D.R.m} {sel : HeightOneSpectrum (𝓞 F) → HeightOneSpectrum (𝓞 E)} {S : Set ℕ} {m2 : ℕ}
  {mu₀ : Tup F E D.what₂.LL S} {cst₀ : LocCst (fieldsOver D F E emb) (rowSG Pr sel mu₀)}
  {L₀ : ChIdx (fieldsOver D F E emb) Pr D.R (QE (X := fieldsOver D F E emb) sel (mu₀ : Chr F E D.what₂.LL))}
  {Tp₀ : TopLev (fieldsOver D F E emb) Pr D.R (QE (X := fieldsOver D F E emb) sel (mu₀ : Chr F E D.what₂.LL))}
  {G₀ : ChGlob (fieldsOver D F E emb) D.R.m} {rho₀ rho₀' jet₀} {DG₀ : ℕ} {psi₀} {du₀ : ℕ} {Ds₀ Ga₀ : ℝ}
  {Q₀ : PerIn (chainOn (X := fieldsOver D F E emb) sel mu₀ cst₀ L₀ Tp₀ u' rho₀ rho₀' jet₀ DG₀)}
  {Z₀ : FmIn (levelOn (X := fieldsOver D F E emb) sel mu₀ cst₀ L₀ Tp₀ u' (rho := rho₀) (rho' := rho₀') (jet := jet₀) (DG := DG₀)
    psi₀ du₀ Ds₀ Ga₀) D.what₂.places} {hI₀ hJ₀} {hQ₀ : Q₀.Ok} {l₀ lf₀ hO₀}
  {mu : Tup F E D.what₂.LL S} {cst : LocCst (fieldsOver D F E emb) (rowSG Pr sel mu)}
  {L : ChIdx (fieldsOver D F E emb) Pr D.R (QE (X := fieldsOver D F E emb) sel (mu : Chr F E D.what₂.LL))}
  {Tp : TopLev (fieldsOver D F E emb) Pr D.R (QE (X := fieldsOver D F E emb) sel (mu : Chr F E D.what₂.LL))}
  {G : ChGlob (fieldsOver D F E emb) D.R.m} {rho rho' jet} {DG : ℕ} {psi} {du : ℕ} {Ds Ga : ℝ}
  {Q : PerIn (chainOn (X := fieldsOver D F E emb) sel mu cst L Tp u' rho rho' jet DG)}
  {Z : FmIn (levelOn (X := fieldsOver D F E emb) sel mu cst L Tp u' (rho := rho) (rho' := rho') (jet := jet) (DG := DG)
    psi du Ds Ga) D.what₂.places} {hI hJ} {hQ : Q.Ok} {l lf hO}
end Main
end GlobalTheory.LvT.StartTie


