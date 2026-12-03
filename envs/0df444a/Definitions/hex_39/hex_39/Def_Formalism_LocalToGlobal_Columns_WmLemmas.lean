-- Prove2me | Definitions.hex_39.hex_39.Def_Formalism_LocalToGlobal_Columns_WmLemmas
-- name    : Formalism_LocalToGlobal_Columns_WmLemmas
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T07:52:30.929296+00:00
-- url     : https://prove2.me/theorems/393902b1-6132-52f2-83ed-372806c12b97
-- title:
--   Wm Lemmas
-- statement:
--   Definitions and structural lemmas for Wm Lemmas, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/WmLemmas.lean

import Mathlib
import Definitions.hex_d2.hex_fc.Def_Formalism_LocalToGlobal_Columns_UnipotentRightActionFunctionsW
import Definitions.hex_c8.hex_08.Def_Formalism_LocalToGlobal_Columns_HeckeSpCount
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Definitions.hex_d3.hex_f9.Def_Formalism_LocalToGlobal_Columns_MemWmPerp
import Definitions.hex_5c.hex_f4.Def_Formalism_LocalToGlobal_Columns_GSetLemmas
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply


set_option autoImplicit false
open NumberField IsDedekindDomain Module Polynomial
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
section Nb
variable {X : Fields} {n : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 X.E))} (V : Type) [AddCommGroup V] [Module X.K V]
end Nb
section Poly
variable {L : Type} [Field L]
end Poly
section HV
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ} (mu : Tup X.F X.E X.K S)
end HV
section FromRel
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ} (mu : Tup X.F X.E X.K S)
end FromRel
section Inh
variable {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K] {a b : ℕ} {SG : Finset (HeightOneSpectrum (𝓞 E))}
  {V V' : Type} [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module K V']
def wmTh0 : WmTh E K a b SG K K := fun _ _ _ =>
  { toFun := fun Φ => Φ 0 • LinearMap.id
    map_add' := fun Φ Ψ => by simp [add_smul]
    map_smul' := fun c Φ => by simp [smul_smul] }
end Inh
section Fub
variable {K : Type} [Field K] [NumberField K] [StarRing K]
end Fub
section Rev
open Pointwise
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
def DecoSet.revSet (P : Ideal (𝓞 E)) (i : ℕ) (d₁ : DecoSet E n ST SG) : Set (DecoSet E n ST SG) :=
  {d | d₁ ∈ d.heckeSet P i}
open Classical in

def DecoSet.revNb (P : Ideal (𝓞 E)) (i : ℕ) (d₁ : DecoSet E n ST SG) : Finset (DecoSet E n ST SG) :=
  if h : (d₁.revSet P i).Finite then h.toFinset else ∅
end Rev
section PhiLem
open Pointwise
variable {E : Type} [Field E] [NumberField E] [StarRing E] {SG : Finset (HeightOneSpectrum (𝓞 E))}
variable {K : Type} [Field K] {a b : ℕ}
end PhiLem
section Gauss
variable {L : Type} [Field L]
end Gauss
section Count
variable (E : Type) [Field E] [NumberField E] [StarRing E]
open Classical in

def WmCount : Prop :=
  ∀ {a b : ℕ} {SG : Finset (HeightOneSpectrum (𝓞 E))} (P : HeightOneSpectrum (𝓞 E)), conjPrime₂ P ≠ P → P ∉ SG → conjPrime₂ P ∉ SG →
    ∀ (d' : DecoSet E a ∅ SG) (d₁ : DecoSet E b ∅ SG) (x : Sp E a →ₗ[E] Sp E b),
      ∃ ρ, ρ ≤ a ∧ ρ ≤ b ∧ ∀ i j,
        ((d₁.revNb P.asIdeal i).filter fun d => wmIntAt P d'.1.N d.1.N x).card =
          (if wmIntAt P d'.1.N d₁.1.N x then gaussBin (Nat.card (𝓞 E ⧸ P.asIdeal)) (b - ρ) i else 0) ∧
        ((d'.heckeNb P.asIdeal j).filter fun d'₁ => wmIntAt P d'₁.1.N d₁.1.N x).card =
          (if wmIntAt P d'.1.N d₁.1.N x then gaussBin (Nat.card (𝓞 E ⧸ P.asIdeal)) (a - ρ) j else 0)
end Count
section ClassRel
open Classical
variable {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K] {a b : ℕ} {SG : Finset (HeightOneSpectrum (𝓞 E))}
  {V V' : Type} [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module K V']
end ClassRel
section RelOf
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ} (mu : Tup X.F X.E X.K S)
def WmKerInv (th : ThM W Ch sel mu (rKg X Pr R)) : Prop :=
  ∀ (g : (mtKGSD W Ch sel mu R.m).G) (d : (mtKGSD W Ch sel mu R.m).D) (d' : (wmKGSD W sel mu).D) (x : (mtKGSD W Ch sel mu R.m).V),
    wmKer W Ch sel mu (rKg X Pr R) th (g • d) d' ((mtKGSD W Ch sel mu R.m).ρ g x) =
      wmKer W Ch sel mu (rKg X Pr R) th d d' x
end RelOf
section Main
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ} (mu : Tup X.F X.E X.K S)
end Main
end Formalism.L2.Col


