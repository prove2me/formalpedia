-- Prove2me | Definitions.hex_c3.hex_6b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_ReadSplit
-- name    : Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_ReadSplit
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T07:17:48.652071+00:00
-- url     : https://prove2.me/theorems/c36b86c9-673a-5325-b534-6dc5d75afd54
-- title:
--   Read Split
-- statement:
--   Definitions and structural lemmas for Read Split, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/ReadSplit.lean

import Definitions.hex_01.hex_42.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_TreeParts
import Definitions.hex_37.hex_28.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_IsTransl
import Definitions.hex_87.hex_9d.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_FieldNOf
import Theorems.hex_d2.hex_79.Thm_Formalism_MainNotions_WeightAlgebra_ClosedFixedPowerForm_fixed
import Theorems.hex_10.hex_30.Thm_Formalism_MainNotions_WeightAlgebra_ClosedSupNormFirstForm_fixed
import Theorems.hex_2e.hex_8c.Thm_Formalism_MainNotions_WeightFamilies_ClosedAbsoluteShare_fixed
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_69.hex_73.Thm_GlobalTheory_CuspRep_CG_IsLoc_loc
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC GlobalTheory.BCT GlobalTheory.LFun Formalism.L2.Host
open PositivityTheory.Rg.Rs PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.SpectralAccumulation PositivityTheory.Rg.BcB.G8
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace PositivityTheory.Rg.BcB.F.RS
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n a b : ℕ}
def parts (P : Pre E n) : List (Σ M : ℕ, Submodule ℂ (Sm E M)) := List.ofFn fun i => ⟨P.N i, P.V i⟩
def twPart (χ : HChar E) (x : Σ M : ℕ, Submodule ℂ (Sm E M)) : Σ M : ℕ, Submodule ℂ (Sm E M) :=
  ⟨x.1, x.2.map (mulChi x.1 χ).toLinearMap⟩
def IsJoin (χ₁ χ₂ : HChar E) (Pa : Pre E a) (Pb : Pre E b) (D : Pre E n) : Prop :=
  parts D = (parts Pa).map (twPart χ₁) ++ (parts Pb).map (twPart χ₂)
def embW (a : ℕ) (w : Pl E) : GLw a w →* GA E a := (finGL E a).comp (locGL E a w)
def embT (a : ℕ) (w : Pl E) : GLw a w →* GA E a := (thetaGL a (conjAd E)).comp (embW a w)
def pairRt (a b : ℕ) (w : Pl E) : Representation ℂ (GLw a w × GLw b w) (H E a b → ℂ) :=
  (rightReg ℂ (H E a b) ℂ).comp ((embW a w).prodMap (embW b w))
def pairRtT (a b : ℕ) (w : Pl E) : Representation ℂ (GLw a w × GLw b w) (H E a b → ℂ) :=
  (rightReg ℂ (H E a b) ℂ).comp ((embT a w).prodMap (embT b w))
def IsSat2 {V : Type} [AddCommGroup V] [Module ℂ V] (w : Pl E) (ρ : Representation ℂ (GLw a w × GLw b w) V) (x : V)
    (Ba Bb : Multiset ℂˣ) : Prop :=
  x ∈ fixed ρ (K2 a b w) ∧ Ba.card = a ∧ Bb.card = b ∧ ∀ ϖ, IsUnifV E w ϖ → ∀ i ≤ a, ∀ j ≤ b,
    heckeVec ρ (K2 a b w) (fun g => Tj ℂ a (Ov E w) ϖ i g.1 * Tj ℂ b (Ov E w) ϖ j g.2) x =
      (satEig (qV E w) a Ba i * satEig (qV E w) b Bb j) • x
def ctT (h : a + b = n) (w : Pl E) (ν : (w.adicCompletion E)ˣ →* ℂˣ) (ϖ : w.adicCompletion E) (k : ℕ) :
    GLw a w × GLw b w → ℂ :=
  ctMu h w ν fun u : UL n w => Tj ℂ n (Ov E w) ϖ k u.1
def JoinEx : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n a b : ℕ) (μ : HChar E) (e : InfinitePlace E → ℤ)
  (Pa : Pre E a) (Pb : Pre E b), IsMu μ e → a + b = n → ∃ D : Pre E n, IsJoin (μ ^ b) (μ ^ a) Pa Pb D
def JoinInf : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n a b : ℕ) (χ₁ χ₂ : HChar E)
  (Pa : Pre E a) (Pb : Pre E b) (D : Pre E n), IsJoin χ₁ χ₂ Pa Pb D → ∀ τ,
  ∑ i, D.m i τ = (∑ i, Pa.m i τ).map (· + expo χ₁ τ) + (∑ i, Pb.m i τ).map (· + expo χ₂ τ)
def JoinSat : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n a b : ℕ) (χ₁ χ₂ : HChar E)
  (Pa : Pre E a) (Pb : Pre E b) (D : Pre E n) (w : Pl E) (Ba Bb : Multiset ℂˣ), IsJoin χ₁ χ₂ Pa Pb D →
  χ₁.UnrAt w → χ₂.UnrAt w → Pa.Sat w Ba → Pb.Sat w Bb →
  D.Sat w (Ba.map (· * χ₁.val w) + Bb.map (· * χ₂.val w))
def TreeInf : Prop := InfTree → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (N : ℕ) (t : Tr E N) (P : Pre E N)
  (τ : E →+* ℂ) (m : Multiset ℂ), t.Good → t.Untw → TreeParts t P → t.space ≠ ⊥ → HasInfCharGL t.space τ m →
  ∑ i, P.m i τ = m
def WeightJoin : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E], GlobalTheory.BCT.Unr E → ∀ (n a b : ℕ) (μ : HChar E)
  (e : InfinitePlace E → ℤ) (π : Submodule ℂ (UA E n → ℂ)) (lam : InfinitePlace E → DomWeight n)
  (n₁ n₂ : (E →+* ℂ) → Multiset ℂ), 1 ≤ n → IsMu μ e → IsAutRepU π → (∀ v, HasWeightAt π v.embedding (lam v)) →
  RealSym n₁ → RealSym n₂ →
  (∀ v, (n₁ v.embedding).map (· + (b : ℂ) * (e v : ℂ) / 2) + (n₂ v.embedding).map (· + (a : ℂ) * (e v : ℂ) / 2) =
    infOfWeight (lam v)) →
  ∀ τ lam', HasWeightAt π τ lam' →
    (n₁ τ).map (· + expo (μ ^ b) τ) + (n₂ τ).map (· + expo (μ ^ a) τ) = infOfWeight lam'
def TreeSat : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (N : ℕ) (t : Tr E N) (P : Pre E N) (w : Pl E),
  t.Good → t.Untw → TreeParts t P →
  (∃ φ ∈ t.space, φ ≠ 0 ∧ ∀ k ∈ KGL w N, finRep E N (locGL E N w k) φ = φ) →
  ∃ B, P.Sat w B ∧ ∀ φ ∈ t.space, φ ≠ 0 → (∀ k ∈ KGL w N, finRep E N (locGL E N w k) φ = φ) →
    IsSatVecGL w ((finRep E N).comp (locGL E N w)) φ B
def PairSat : Prop := TreeSat → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (a b : ℕ) (s₁ : Tr E a) (s₂ : Tr E b)
  (Pa : Pre E a) (Pb : Pre E b) (w : Pl E) (G : H E a b → ℂ), s₁.Good → s₂.Good → s₁.Untw → s₂.Untw → TreeParts s₁ Pa →
  TreeParts s₂ Pb → G ∈ pairSpace s₁.space s₂.space → G ≠ 0 → G ∈ fixed (pairRt a b w) (K2 a b w) →
  ∃ Ba Bb, Pa.Sat w Ba ∧ Pb.Sat w Bb ∧ IsSat2 w (pairRt a b w) G Ba Bb
def ThetaSat2 : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (a b : ℕ) (w u : Pl E) (G : H E a b → ℂ)
  (Ba Bb : Multiset ℂˣ), IsSplitAt w → ConjPl w u → IsSat2 u (pairRt a b u) G Ba Bb →
  IsSat2 w (pairRtT a b w) G (Ba.map (·⁻¹)) (Bb.map (·⁻¹))
def CtSat : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n a b : ℕ) (h : a + b = n) (w : Pl E)
  (ν : (w.adicCompletion E)ˣ →* ℂˣ) (c : ℂˣ) (V : Type) [AddCommGroup V] [Module ℂ V]
  (ρ : Representation ℂ (GLw a w × GLw b w) V) (x : V) (Ba Bb : Multiset ℂˣ), IsSplitAt w →
  ν = GlobalTheory.SmGL.unrChar (w.adicCompletion E) c → IsSat2 w ρ x Ba Bb → ∀ ϖ, IsUnifV E w ϖ → ∀ k ≤ n,
    heckeVec ρ (K2 a b w) (ctT h w ν ϖ k) x =
      satEig (qV E w) n (Ba.map (· * c ^ b) + Bb.map (· * c ^ a)) k • x
def MuLoc : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E], GlobalTheory.BCT.Unr E → ∀ (μ : HChar E)
  (e : InfinitePlace E → ℤ) (w : Pl E), IsMu μ e → μ.UnrAt w →
  μ.loc w = GlobalTheory.SmGL.unrChar (w.adicCompletion E) (μ.val w) ∧ (∀ k : ℕ, (μ ^ k).UnrAt w ∧ (μ ^ k).val w = μ.val w ^ k) ∧
    ∀ u, IsSplitAt w → ConjPl w u → μ.UnrAt u ∧ μ.val u = (μ.val w)⁻¹
def SatAtU (π : Submodule ℂ (UA E n → ℂ)) (w : Pl E) (B : Multiset ℂˣ) : Prop :=
  ∃ σ : SmIrr (GLw n w), IsCompAlong π (locU n w) ((cLoc w).comp (locU n w).subtype) σ.ρ ∧ HasSatGL w σ.ρ B
def SatSplit : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (π : Submodule ℂ (UA E n → ℂ))
  (D : Pre E n) (w : Pl E) (B : Multiset ℂˣ), SatAtU π w B → D.Sat w B → D.SplitAt π w
def SatConj : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (π : Submodule ℂ (UA E n → ℂ))
  (w u : Pl E) (B : Multiset ℂˣ), IsAutRepU π → IsSplitAt w → ConjPl w u → SatAtU π w B → SatAtU π u (B.map (·⁻¹))
def ReadSplit : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E], GlobalTheory.BCT.Unr E → ∀ (n a b : ℕ) (h : a + b = n)
  (μ : HChar E) (e : InfinitePlace E → ℤ) (π : Submodule ℂ (UA E n → ℂ)) (s₁ : Tr E a) (s₂ : Tr E b) (Pa : Pre E a)
  (Pb : Pre E b) (D : Pre E n) (G : H E a b → ℂ) (w : Pl E) (B : Multiset ℂˣ) (ϖ : w.adicCompletion E),
  IsMu μ e → IsAutRepU π → s₁.Good → s₂.Good → s₁.Untw → s₂.Untw → TreeParts s₁ Pa → TreeParts s₂ Pb →
  IsJoin (μ ^ b) (μ ^ a) Pa Pb D → G ∈ pairSpace s₁.space s₂.space → G ≠ 0 → IsSplitAt w → μ.UnrAt w → SatAtU π w B →
  IsUnifV E w ϖ →
  (G ∈ fixed (pairRt a b w) (K2 a b w) →
    (∀ k ≤ n, heckeVec (pairRt a b w) (K2 a b w) (ctT h w (μ.loc w) ϖ k) G = satEig (qV E w) n B k • G) →
    D.Sat w B ∧ D.SplitAt π w) ∧
  ∀ u, ConjPl w u → G ∈ fixed (pairRt a b u) (K2 a b u) →
    (∀ k ≤ n, heckeVec (pairRtT a b w) (K2 a b w) (ctT h w (μ.loc w) ϖ k) G = satEig (qV E w) n B k • G) →
    D.Sat u (B.map (·⁻¹)) ∧ D.SplitAt π u
end PositivityTheory.Rg.BcB.F.RS
end


