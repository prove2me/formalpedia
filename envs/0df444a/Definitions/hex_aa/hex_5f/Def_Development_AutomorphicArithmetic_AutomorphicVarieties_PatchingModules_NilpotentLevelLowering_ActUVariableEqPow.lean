-- Prove2me | Definitions.hex_aa.hex_5f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_NilpotentLevelLowering_ActUVariableEqPow
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_NilpotentLevelLowering_ActUVariableEqPow
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T00:29:57.059971+00:00
-- url     : https://prove2.me/theorems/aa5fe6ef-ae94-5325-a294-5707caee4c0a
-- title:
--   Act UVariable Eq Pow
-- statement:
--   Definitions and structural lemmas for Act UVariable Eq Pow, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/NilpotentLevelLowering/ActUVariableEqPow.lean

import Definitions.hex_a7.hex_95.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_NilpotentLevelLowering_LevelModule
import Theorems.hex_26.hex_b0.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_sum
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.N ValuativeRel IsLocalRing
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.LocGL GlobalTheory.GalOfCusp GlobalTheory.SmGL GlobalTheory.SplitWeil
open UpperTheory.V.Alg UpperTheory.V.W UpperTheory.V.Hi UpperTheory.V.AlgebraTools UpperTheory.V.Pa UpperTheory.V.Pa.Lev
open scoped TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace UpperTheory.V.Pa.Lev
def homComp {l : ℕ} [Fact l.Prime] {L : Loc} {G G' G'' : Glob l L} (e : G.Hom G') (h : G'.Hom G'') : G.Hom G'' where
  p := h.p.comp e.p
  cont := h.cont.comp e.cont
  surj := h.surj.comp e.surj
  η g := (h.η _).trans (e.η g)
  c := by rw [MonoidHom.comp_apply, e.c, h.c]
  ε g := (h.ε _).trans (e.ε g)
  φ v g := by rw [MonoidHom.comp_apply, e.φ, h.φ]
  φu v g := by rw [MonoidHom.comp_apply, e.φu, h.φu]
def emb (O R : Type) [CommRing O] [CommRing R] [Algebra O R] {q n : ℕ} (j : Fin q) : MvPolynomial (Fin n) O →+* PU R q n :=
  (MvPolynomial.rename fun i => (j, i) : MvPolynomial (Fin n) R →ₐ[R] PU R q n).toRingHom.comp (MvPolynomial.map (algebraMap O R))
structure HkHyp (O : Type) {R V : Type} [CommRing O] [CommRing R] [Algebra O R] [AddCommGroup V] [Module R V] {q n : ℕ}
    (Nq : Fin q → ℕ) (act : PU R q n →ₐ[R] Module.End R V) (e : Fin q → Module.End R V) (W : Fin q → Submodule R V) : Prop where
  ee : ∀ j j', Commute (e j) (e j')
  eX : ∀ j j' i, j ≠ j' → Commute (e j) (act (MvPolynomial.X (j', i)))
  esym : ∀ j (z : MvPolynomial (Fin n) O), z.IsSymmetric → Commute (e j) (act (emb O R j z))
  sum : ∀ j (ι : Type) [Fintype ι] (a b : ι → MvPolynomial (Fin n) O), Hk.IsDual a b →
    ∑ i, act (emb O R j (a i)) * e j * act (emb O R j (b i)) = act (emb O R j (Hk.NN n (Nq j : O)))
  WX : ∀ j j' i, j ≠ j' → ∀ v ∈ W j, act (MvPolynomial.X (j', i)) v ∈ W j
  We : ∀ j j', j ≠ j' → ∀ v ∈ W j, e j' v ∈ W j
  tr : ∀ j (x : MvPolynomial (Fin n) O), ∀ v ∈ W j,
    e j (act (emb O R j x) v) = act (emb O R j (Hk.dd (Hk.NN n (Nq j : O) * x))) v
section Th
variable {L : Type} [Field L] [NumberField L] {n q : ℕ} {w : Fin q → Plc L} {A M : Type} [CommRing A] [AddCommGroup M] [Module A M]
abbrev qj (w : Fin q → Plc L) (j : Fin q) : ℕ := resCard ((w j).adicCompletion L)
structure ThData (l : ℕ) (ρ : Representation A (GV n w) M) (x δ : ∀ j, ((w j).adicCompletion L)ˣ) where
  Θ1 : ∀ j, (Fin n → ((w j).adicCompletion L)ˣ) →* (Module.End A (fixd ρ (UC n w fun _ => ellC l _)))ˣ
  h1 : IsThetaQ ρ (fun _ => ellC l _) Θ1
  Θw : ∀ j, (Fin n → ((w j).adicCompletion L)ˣ) →* (Module.End A (fixd ρ (UC n w fun _ => ⊤)))ˣ
  hw : IsThetaQ ρ (fun _ => ⊤) Θw
  act1 : PUY A q n →ₐ[A] Module.End A (fixd ρ (UC n w fun _ => ellC l _))
  act_uVariable_eq_pow : ∀ j i, act1 (uV A j i) = ((qj w j : A) ^ (i : ℕ)) • (Θ1 j (Pi.mulSingle i (x j)) : Module.End A _)
  act_yVariable : ∀ j i, act1 (1 + yV A j i) = (Θ1 j (Pi.mulSingle i (δ j)) : Module.End A _)
  actw : PU A q n →ₐ[A] Module.End A (fixd ρ (UC n w fun _ => ⊤))
  actw_u : ∀ j i, actw (MvPolynomial.X (j, i)) = ((qj w j : A) ^ (i : ℕ)) • (Θw j (Pi.mulSingle i (x j)) : Module.End A _)
end Th
variable {l : ℕ} [Fact l.Prime] {L Ω : Type} [Field L] [NumberField L] [IsCMField L] [Field Ω] [Algebra L Ω] [IsAlgClosure L Ω]
  {s : HidaSetting l L Ω} {V0 : s.Lev} {O : Type} [CommRing O] [IsLocalRing O] [Algebra ℤ_[l] O] {n : ℕ}
  {r : Resid V0.frame O n} {B : UniversalOrdinaryDeterminantRing r} {J : Ideal B.B} {D : ℕ} {b : TWBase (pairOf B.u) J Empty D}
  {V : s.Lev} {h : (globOf r V).Hom (globOf r V0)} {q : ℕ} {w : Fin q → Plc L}
def LocOk (A : LevMod b h w) (x δ : ∀ j, ((w j).adicCompletion L)ˣ) (ph ta : Fin q → (globOf r V).G₀) : Prop :=
  ∃ ι : Qbar l ≃+* ℂ, (∀ m : A.P, (∀ y : LevPt A ι, y.sp m = 0) → m = 0) ∧ ∀ (y : LevPt A ι) j,
    LocRel l (x j) (δ j) (y.σ j).ρ ((mat y.rep (ph j)).map ι) ((mat y.rep (ta j)).map ι)
end UpperTheory.V.Pa.Lev


