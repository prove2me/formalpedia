-- Prove2me | Definitions.hex_4a.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CuspReadTOfCuspRead
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CuspReadTOfCuspRead
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T06:46:10.65226+00:00
-- url     : https://prove2.me/theorems/4ad52c77-6c05-5419-b1e3-285a89579c7b
-- title:
--   Cusp Read TOf Cusp Read
-- statement:
--   Definitions and structural lemmas for Cusp Read TOf Cusp Read, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CuspReadTOfCuspRead.lean

import Mathlib
import Definitions.hex_c2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CGTrue
import Definitions.hex_42.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_RecTExists
import Definitions.hex_31.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RecTExistsIff
import Definitions.hex_04.hex_33.Def_CompanionTheory_EightfoldTheory_ZeroLevelTheory_LocalLanglands_Imports
import Definitions.hex_ea.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_Nontrivial
import Definitions.hex_a0.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CuspidalOfLocalLanglands
import Definitions.hex_d9.hex_c0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CGTrueT
import Theorems.hex_f9.hex_6c.Thm_Formalism_L2_NT_IsTeich_injective
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_69.hex_73.Thm_GlobalTheory_CuspRep_CG_IsLoc_loc
import Theorems.hex_43.hex_79.Thm_GlobalTheory_CuspRep_ParLawsT_isRecT_locRecT
import Theorems.hex_74.hex_bf.Thm_GlobalTheory_CuspRep_ParLaws_isRec_locRec
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_a1.hex_c9.Thm_GlobalTheory_RecT_isRecT_iff
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_c2.hex_f5.Thm_UpperTheory_Zero_LLC_isRecT_of_isRec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands
open GlobalTheory.CuspRep GlobalTheory.HeightCounting
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace GlobalTheory.RecT
abbrev RecFam : Type 1 :=
  ∀ {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] {A : ValuationSubring Ω}
    {w : HeightOneSpectrum (𝓞 E)} (h : IsPlaceOver A w), IrrGL (w.adicCompletion E) → WD h
set_option synthInstance.maxHeartbeats 400000
variable {R : Ranks} {H : Formalism.BasicNotions.Host R}
def compG {a : ℕ} (π : HostCGu H a) (w : PlE H) : IrrGL (w.adicCompletion H.E) :=
  haveI := host_isCMField H; ⟨a, ParLaws.toCl (π.1.loc w)⟩
def AllGood {a : ℕ} (π : HostCGu H a) : Prop := ∀ w : PlE H, Good (compG π w)
variable {Ω : Type} [Field Ω] [Algebra H.E Ω] [IsAlgClosure H.E Ω]
def locGR (rc : RecFam) (pl : Formalism.GaloisCohomology.Places H.E Ω) {a : ℕ} (π : HostCGu H a) (w : PlE H) : WD (pl.2 w) :=
  rc (pl.2 w) (compG π w)
end GlobalTheory.RecT
namespace GlobalTheory.RecT
open GlobalTheory.RowTie
structure CGTrueT (rc : RecFam) (D : D7) (T : WDTie D.nd D.naut) where
  isRecT : ∀ w, IsRecT (D.nd.plOm.2 w) (rc (D.nd.plOm.2 w))
  e : ∀ a, D.naut.CG a ↪ HostCGu D.host a
  surj : ∀ a, 0 < a → ∀ π : HostCGu D.host a, AllGood π → ∃ σ, e a σ = π
  zero : IsEmpty (D.naut.CG 0)
  loc : ∀ a (π : D.naut.CG a) w, Good (compG (e a π) w) → T.e w (D.naut.locG π w) = locGR rc D.nd.plOm (e a π) w
  tw : haveI := host_isCMField D.host; ∀ a (π : D.naut.CG a) (χ : D.naut.CG 1), e a (D.naut.tw π χ) = (e a π).tw (e 1 χ)
  inf : haveI := host_isCMField D.host; ∀ a (π : D.naut.CG a) τ, D.naut.infG π τ = (e a π).infChar τ
  csd : haveI := host_isCMField D.host; ∀ a (π : D.naut.CG a), D.naut.csd π ↔ (e a π).IsCsd
variable {rc : RecFam} {D : D7} {T : WDTie D.nd D.naut}
def cgTrueT_of_cgTrue (hD : GlobalTheory.Published.DepthZeroTypeInertia) {hL : GlobalTheory.Published.LocalLanglandsGL} (C : CGTrue hL D T) :
    CGTrueT (fun h => ParLaws.locRec hL h) D T where
  isRecT w := (isRecT_iff _).2 (UpperTheory.Zero.LLC.isRecT_of_isRec hD (ParLaws.isRec_locRec hL (D.nd.plOm.2 w)))
  e := C.e
  surj a ha π _ := C.surj a ha π
  zero := C.zero
  loc a π w _ := C.loc a π w
  tw := C.tw
  inf := C.inf
  csd := C.csd
set_option maxHeartbeats 2000000 in

def trueCGT (hD : GlobalTheory.Published.DepthZeroTypeInertia) (hL : GlobalTheory.Published.LocalLanglandsGL)
    (hF : GlobalTheory.Published.AutomorphicFormsFiniteGL) (D : D7) (hE : IsEmpty D.nd.Loc) (T : WDTie D.nd D.naut)
    (η η' : HostCGu D.host 1)
    (h1 : ∀ w, (ParLaws.locG hL D.nd.plOm η w).unr)
    (h2 : ∀ w, ¬ IsSplitPl D.host w → (ParLaws.locG hL D.nd.plOm η w).frobEig = {-1})
    (h3 : ∀ w, (ParLaws.locG hL D.nd.plOm η' w).unr ∧
      (ParLaws.locG hL D.nd.plOm η' w).frobEig = (ParLaws.locG hL D.nd.plOm η w).frobEig.map (·⁻¹))
    (h4 : ∀ w w', IsSplitPl D.host w → IsConjPl D.host w w' → ∀ a b : ℂ, (ParLaws.locG hL D.nd.plOm η w).frobEig = {a} →
      (ParLaws.locG hL D.nd.plOm η w').frobEig = {b} → a * b = 1) :
    CGTrueT (fun h => ParLaws.locRec hL h) (setCG D hE (trueK hL hF D T η η' h1 h2 h3 h4)) (wdCG hE _ T) :=
  cgTrueT_of_cgTrue hD (trueCG hL hF D hE T η η' h1 h2 h3 h4)
def CGTrueT.equivGood (C : CGTrueT rc D T) (a : ℕ) (h : 0 < a) :
    {σ : D.naut.CG a // AllGood (C.e a σ)} ≃ {π : HostCGu D.host a // AllGood π} :=
  Equiv.ofBijective (fun σ => ⟨C.e a σ.1, σ.2⟩)
    ⟨fun σ τ hst => Subtype.ext ((C.e a).injective (congrArg Subtype.val hst)),
     fun π => let ⟨σ, hσ⟩ := C.surj a h π.1 π.2; ⟨⟨σ, hσ ▸ π.2⟩, Subtype.ext hσ⟩⟩
section Read
open Formalism.MainNotions Formalism.MainNotions.N ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 GlobalTheory.UnitaryBC GlobalTheory.FormDict GlobalTheory.DefiniteBC
def recMapT {R : Ranks} {H : Host R} {what₂ : Rows.Data R} {N : NData R H what₂} {A : NAut N} (T : WDTie N A)
    (rc : RecFam) : RecMap A :=
  fun w _ σ => (T.e w).symm (rc (N.plOm.2 w) (cls (ParLaws.toRep σ)))
def CuspReadT {R : Ranks} {H : Host R} {what₂ : Rows.Data R} {N : NData R H what₂} {A : NAut N} (rc : RecMap A) : Prop :=
  ∀ (a : ℕ) (P : CuspSub H.E a), 1 ≤ a → P.IsCsd →
    (∀ w : PlE H, ∃ σ, P.IsLocComp w σ ∧ Good (cls (ParLaws.toRep σ))) → ∃ π : A.CG a, A.csd π ∧
    (∀ w σ, P.IsLocComp w σ → A.locG π w = rc w a σ) ∧ ∀ τ m, P.HasInfChar τ m → A.infG π τ = m
end Read
end GlobalTheory.RecT
namespace GlobalTheory.RecT
open GlobalTheory.RowTie
def ofShared {hT : UpperTheory.Zero.LLC.RecTExists} {D : D7} {T : WDTie D.nd D.naut} (C : GlobalTheory.HeightCounting.CGTrueT hT D T) :
    GlobalTheory.RecT.CGTrueT (fun h => ParLawsT.locRecT hT h) D T where
  isRecT w := (GlobalTheory.RecT.isRecT_iff _).2 (ParLawsT.isRecT_locRecT hT (D.nd.plOm.2 w))
  e := C.e
  surj a ha π hπ := C.surj a ha π hπ
  zero := C.zero
  loc a π w _ := C.loc a π w
  tw := C.tw
  inf := C.inf
  csd := C.csd
end GlobalTheory.RecT
end


