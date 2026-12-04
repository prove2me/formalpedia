-- Prove2me | Definitions.hex_8c.hex_93.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExtUHInjective
-- name    : Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExtUHInjective
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T11:32:08.537836+00:00
-- url     : https://prove2.me/theorems/8c93c1ae-388a-5426-b46d-7f451dd31313
-- title:
--   Ext UHInjective
-- statement:
--   Definitions and structural lemmas for Ext UHInjective, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ExtUHInjective.lean

import Mathlib
import Definitions.hex_ac.hex_55.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PredMemGamRanks
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_fc.hex_9c.Thm_GlobalTheory_Mem_Col2_nV_mem_gamRanks
import Theorems.hex_a2.hex_e5.Thm_GlobalTheory_Mem_Col2_pred_mem_gamRanks

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
section
namespace GlobalTheory.Mem.Col2
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Matrix
section StepOk
variable {X : Fields} {n : ℕ} {ST SG Q : Finset (HeightOneSpectrum (𝓞 X.E))}
  (y : Ys X n) (β : Type) [Fintype β] [DecidableEq β] (Λ : β → LevFam X.E X.K n SG) (Θ : β → LevQFam X.E X.K n Q)
  (pref : DecoF X.E n ST SG Q → Prop)
instance ptYInst (Λ : LevFam X.E X.K n SG) (Θ : LevQFam X.E X.K n Q) : MulAction (FrmG Λ Θ) (PtY ST SG Q y) := ptYAct y Λ Θ
def stabAut (b : β) (p : (stepY ST y β Λ Θ pref).D b) :
    MulAction.stabilizer ((stepY ST y β Λ Θ pref).G b) p →* autO p.1.1.deco.1.N where
  toFun g := ⟨g.1.1.1, g.1.1.2, (congrArg (fun q : PtY ST SG Q y => q.1.1.deco.1.N) g.2 : Formalism.HermitianLatticesTheory.gmap g.1.1.1 p.1.1.deco.1.N = p.1.1.deco.1.N)⟩
  map_one' := rfl
  map_mul' _ _ := rfl
end StepOk
section TOk
variable {X : Fields} {n : ℕ} {ST SG Q : Finset (HeightOneSpectrum (𝓞 X.E))}
  (y : Ys X n) (β : Type) [Fintype β] [DecidableEq β] (Λ : β → LevFam X.E X.K n SG) (Θ : β → LevQFam X.E X.K n Q)
  (pref : DecoF X.E n ST SG Q → Prop) (T : ℕ)
end TOk
section AtOk
variable {X : Fields} {Pr : Primes X} {R : Ranks}
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ}
  (mu : Tup X.F X.E X.K S) (cst : LocCst X (rowSG Pr sel mu)) (L : ChIdx X Pr R (QE sel (mu : Chr X.F X.E X.K)))
  (Tp : TopLev X Pr R (QE sel (mu : Chr X.F X.E X.K)))
end AtOk
section Til
variable {E : Type} [Field E] [NumberField E] [StarRing E] {N n : ℕ} (hN : N = n + 1)
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
variable (d : DecoSet E n ∅ SG) {pi : 𝓞 E} (hT : ∀ P : ST, cO E pi ∉ P.1.asIdeal) (hG : ∀ w : SG, pi ∉ w.1.asIdeal)
include hT hG
end Til
namespace Law
open Formalism.L2.Forms
section General
variable {E K ι : Type} [Field E] [NumberField E] [StarRing E] [Field K] [NumberField K] [StarRing K] [Fintype ι] {n : ℕ}
  (S : GStep E K n) (emb : ι → E →+* K) (σ : K →+* ℂ) (lam : ι → DomWeight n)
end General
section Dia
variable {E K ι : Type} [Field E] [NumberField E] [StarRing E] [Field K] [NumberField K] [StarRing K] [Fintype ι] {R : Ranks}
  {I : ChainIn E K ι R} (J : AtIn I) (emb : ι → E →+* K) (σ : K →+* ℂ)
end Dia
section Laws
variable {E K ι : Type} [Field E] [NumberField E] [StarRing E] [Field K] [NumberField K] [StarRing K] [Fintype ι]
variable {R : Ranks} {I : ChainIn E K ι R} (J : AtIn I) (emb : ι → E →+* K) (σ : K →+* ℂ)
end Laws
end Law
namespace Princ
variable (X : Fields) (Pr : Primes X) (R : Ranks) (u : Pr.Word)
theorem N_succ (j : ℕ) : R.N j = (R.N j - 1) + 1 := by
  have := R.N_pos j
  omega
def lev (n : ℕ) : LevFam X.E X.K n Pr.vGs := fun _ => ⟨⊥, 1⟩
def top : TopLev X Pr R ∅ where
  levG j := lev X Pr (R.N j)
  levQ j := LevQFam.top _ _ _ _
  pref u j p := j = R.m → ∃ d, p.deco = DecoSet.tilH (N_succ R j) (Pr.piT u) d
variable (Jt : ∀ i, (Formalism.L2.Ker.DVar X.Tau (R.N i) (R.N (i + 1)) →₀ ℕ) → ℂ)
def chainIn : ChainIn X.E X.K X.Tau R where
  S i := stepY (Pr.vT u) (Ys.triv X _) Unit (fun _ => (top X Pr R).levG i) (fun _ => (top X Pr R).levQ i) ((top X Pr R).pref u i)
  rho _ _ := 1
  rho' _ _ := 1
  jet i _ _ := Formalism.L2.Ker.jetMap (Jt i) 0
  DG := DGam X.E R
@[reducible] def stepX : GStep X.E X.K (R.N R.m - 1) :=
  stepY ∅ (Ys.triv X _) Unit (fun _ => lev X Pr _) (fun _ => LevQFam.top _ _ _ ∅) fun _ => True
def perIn (sg : X.Tau → DomWeight (R.N R.m - 1)) : PerIn (chainIn X Pr R u Jt) where
  S' := stepX X Pr R
  b0 := ()
  til _ p := ⟨(⟨(DecoSet.tilH (N_m_succ R) (Pr.piT u) p.1.1.deco, fun P => absurd P.2 (Finset.notMem_empty _)),
    fun P => absurd P.2 (Finset.notMem_empty _)⟩, ∅), rfl⟩
  ext _ := ((extUH (N_m_succ R)).comp (MonoidHom.fst _ _)).prod 1
  sg := sg
  tz := star ((Pr.piT u : 𝓞 X.E) : X.E)
  H _ := ⊤
def atIn (psi : ∀ P : Pr.vT u, AddChar (Res P.1) ℂ) : AtIn (chainIn X Pr R u Jt) where
  T := Pr.T u
  ST := Pr.vT u
  A i := tdatY (Pr.vT u) (Pr.T u) (Ys.triv X _) Unit (fun _ => (top X Pr R).levG i) (fun _ => (top X Pr R).levQ i)
    ((top X Pr R).pref u i)
  psi := psi
  duStar := 1
  Dstar := 1
  GamP := 2
variable {X Pr R}
def fmIn {E K ι : Type} [Field E] [NumberField E] [Field K] [Fintype ι] {R : Ranks} {I : ChainIn E K ι R}
    (J : AtIn I) (Pl : Rows.Places K) (e : J.ST ≃ ι) : FmIn J Pl where
  tauOf _ := e
  seenP _ := true
  beOn _ := 1
  beOn_nonneg _ := zero_le_one
  thFree _ _ _ _ := 1
  thFree_nonneg _ _ _ _ := zero_le_one
end Princ
section Checks
example {E K ι : Type} [Field E] [NumberField E] [StarRing E] [Field K] [NumberField K] [StarRing K] [Fintype ι] {R : Ranks}
    (I : ChainIn E K ι R) (emb : ι → E →+* K) (σ : K →+* ℂ) (h : I.Ok) (hc : ι → HCParam R) :
    (I.chain emb σ h hc).DGam = I.DG := rfl
example (R : Ranks) : R.N R.m - 1 ∈ gamRanks R ∧ R.nV ∈ gamRanks R := ⟨pred_mem_gamRanks R, nV_mem_gamRanks R⟩
end Checks
end GlobalTheory.Mem.Col2
end


