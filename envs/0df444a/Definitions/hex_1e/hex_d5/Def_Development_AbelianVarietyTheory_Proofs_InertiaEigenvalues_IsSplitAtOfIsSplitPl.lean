-- Prove2me | Definitions.hex_1e.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSplitAtOfIsSplitPl
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSplitAtOfIsSplitPl
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T11:58:39.020373+00:00
-- url     : https://prove2.me/theorems/1ed5c3fd-92e5-5d1a-9c18-5f65b91b01fe
-- title:
--   Is Split At Of Is Split Pl
-- statement:
--   Definitions and structural lemmas for Is Split At Of Is Split Pl, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsSplitAtOfIsSplitPl.lean

import Mathlib
import Definitions.hex_04.hex_30.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnramBridgeHolds
import Definitions.hex_3c.hex_7a.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_BaseChangeDistinctness
import Definitions.hex_e1.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BaseChangeDefiniteUnitary_20665dd4fcc731d3
import Definitions.hex_89.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqOfNodupSumMultisetOfEq
import Definitions.hex_07.hex_45.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsIrreducibleIffOfLinearEquiv
import Definitions.hex_27.hex_18.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DualIsoDetGenMNeZero
import Definitions.hex_7d.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HostCmData
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_f4.hex_67.Thm_GlobalTheory_CuspRep_CG_IsCsd_twist
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp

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
open GlobalTheory.CuspRep GlobalTheory.PRep GlobalTheory.UnitaryBC Formalism.BasicNotions Formalism.MainNotions.N
namespace GlobalTheory.DefiniteBC
section Weight
open GlobalTheory.Branching GlobalTheory.ValCmp
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
end Weight
section Discrete
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
variable {E : Type} [Field E] [NumberField E]
abbrev LocIrr (w : HeightOneSpectrum (𝓞 E)) (n : ℕ) : Type 1 := SmIrr (GL (Fin n) (w.adicCompletion E))
def spehInd {a d N : ℕ} (h : ∑ _ : Fin d, a = N) {w : HeightOneSpectrum (𝓞 E)} (σ : LocIrr w a) :=
  GlobalTheory.SmGL.multiProd (GlobalTheory.SmGL.stdBlocks (fun _ : Fin d => a) h) fun k =>
    GlobalTheory.SmGL.twist σ.ρ (GlobalTheory.SmGL.detChar (Fin a) (GlobalTheory.SmGL.absPow (w.adicCompletion E) (((d : ℂ) - 1) / 2 - (k : ℕ))))
def IsSpehQuot {a d N : ℕ} (h : ∑ _ : Fin d, a = N) {w : HeightOneSpectrum (𝓞 E)} (σ : LocIrr w a)
    (σ' : LocIrr w N) : Prop :=
  ∃ f : (spehInd h σ).IntertwiningMap σ'.ρ, Function.Surjective f
def spehInf (d : ℕ) (m : Multiset ℂ) : Multiset ℂ :=
  ((List.range d).map fun k : ℕ => m.map (· + (((d : ℂ) - 1) / 2 - k))).sum
variable (E) in

def DiscreteSpectrum [IsCMField E] : Prop :=
  ∀ N : ℕ, 1 ≤ N → ∀ V : Submodule ℂ (Sm E N), IsDiscrete V →
    ∃ (a d : ℕ) (h : ∑ _ : Fin d, a = N) (P : CuspSub E a), (IsCsdGL V → P.IsCsd) ∧
      (∀ w σ', IsLocCompGL V w σ' → GlobalTheory.SmGL.IsUnitarisable σ'.ρ ∧
        ∃ σ, P.IsLocComp w σ ∧ GlobalTheory.SmGL.IsUnitarisable σ.ρ ∧ IsSpehQuot h σ σ') ∧
      ∀ τ m', HasInfCharGL V τ m' → ∃ m, P.HasInfChar τ m ∧ m' = spehInf d m
end Discrete
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} {N : NData R H what₂}
attribute [local instance] host_isCMField
abbrev RecMap (A : NAut N) : Type 1 := ∀ (w : PlE H) (n : ℕ), LocIrr w n → A.LP w
variable {A : NAut N}
def lpSumList {w : PlE H} (L : List (A.LP w)) : A.LP w := L.foldr A.lpSum (A.lpZero w)
def RecProd (rc : RecMap A) : Prop :=
  ∀ (w : PlE H) (c n : ℕ) (d : Fin c → ℕ) (h : ∑ i, d i = n) (σ : ∀ i, LocIrr w (d i)) (σ' : LocIrr w n),
    Nonempty (σ'.ρ.Equiv (locProd h w σ)) → rc w n σ' = lpSumList (List.ofFn fun i => rc w (d i) (σ i))
def RecSpeh (rc : RecMap A) : Prop :=
  ∀ (w : PlE H) (a d n : ℕ) (h : ∑ _ : Fin d, a = n) (P : CuspSub H.E a) (σ : LocIrr w a) (σ' : LocIrr w n),
    P.IsLocComp w σ → GlobalTheory.SmGL.IsUnitarisable σ.ρ → IsSpehQuot h σ σ' →
    rc w n σ' = lpSumList ((List.range d).map fun k : ℕ => A.lpTw (rc w a σ) (((d : ℝ) - 1) / 2 - k))
def RecSatake (rc : RecMap A) : Prop :=
  ∀ (w : PlE H) (n : ℕ) (σ : LocIrr w n) (S : Multiset ℂˣ), GlobalTheory.LFun.HasSatGL w σ.ρ S →
    A.unr (rc w n σ) ∧ A.frobEig (rc w n σ) = S.map fun z => ((z⁻¹ : ℂˣ) : ℂ)
def CuspRead (rc : RecMap A) : Prop :=
  ∀ (a : ℕ) (P : CuspSub H.E a), 1 ≤ a → P.IsCsd → ∃ π : A.CG a, A.csd π ∧
    (∀ w σ, P.IsLocComp w σ → A.locG π w = rc w a σ) ∧ ∀ τ m, P.HasInfChar τ m → A.infG π τ = m
def IsSatAt {n : ℕ} (U : Submodule ℂ (UA H.E n → ℂ)) (w : PlE H) (α : Fin (n / 2) → ℂˣ) : Prop :=
  ∃ (s : w.adicCompletion H.E →+* w.adicCompletion H.E) (ϖ : w.adicCompletion H.E) (q : ℕ),
    (∀ x : H.E, s (algebraMap H.E _ x) = algebraMap H.E _ (IsCMField.complexConj H.E x)) ∧
      Formalism.UG.IsUnramInv ϖ s q ∧ HasSatAt U w s ϖ q α
def UnitaryRead (B : NBC A) (rc : RecMap A) : Prop :=
  ∀ j : ℕ, 1 ≤ j → j ≤ R.m → ∀ π : B.AU j, ∃ U : Submodule ℂ (UA H.E R.nV → ℂ), IsAutRepU U ∧
    (∀ w : PlE H, IsSplitPl H w → ∀ σ : LocIrr w R.nV,
      IsCompAlong U (locU R.nV w) ((cLoc w).comp (locU R.nV w).subtype) σ.ρ → B.locAU j π w = rc w R.nV σ) ∧
    (∀ w : PlE H, ¬ IsSplitPl H w → B.sphAU j π w →
      ∃ α, IsSatAt U w α ∧ B.satAU j π w = Finset.univ.val.map fun i => (α i : ℂ)) ∧
    ∀ τ : H.E →+* ℂ, ∃ lam, HasWeightAt U τ lam ∧ B.infW j (B.wtAU j π) τ = infOfWeight lam
end GlobalTheory.DefiniteBC
end


