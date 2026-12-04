-- Prove2me | Definitions.hex_37.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemPrinCongOfSm
-- name    : Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemPrinCongOfSm
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T00:04:05.112392+00:00
-- url     : https://prove2.me/theorems/378e3031-86da-5c56-a338-53c07b37087c
-- title:
--   Mem Prin Cong Of Sm
-- statement:
--   Definitions and structural lemmas for Mem Prin Cong Of Sm, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/MemPrinCongOfSm.lean

import Mathlib
import Definitions.hex_a8.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedLtOfMem
import Definitions.hex_c4.hex_19.Def_Formalism_LocalToGlobal_Columns_RecLevelTop
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e9.hex_39.Thm_GlobalTheory_Mem_Col2_PtExist_mat_mulVec
import Theorems.hex_f7.hex_3f.Thm_GlobalTheory_Mem_Col2_PtExist_mat_symm_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.TopStep Matrix
open GlobalTheory.Mem.Col2.PtExist (mat mat_mulVec mat_symm_mul)
open scoped TensorProduct
namespace GlobalTheory.Mem.ColAd
section Small
variable {k Γ : Type} [Field k] [LinearOrderedCommGroupWithZero Γ] (v : Valuation k Γ) {n : ℕ}
def Sm (γ : Γ) (A : Matrix (Fin n) (Fin n) k) : Prop := ∀ i j, v (A i j) ≤ γ
variable {v} {γ δ : Γ} {A B : Matrix (Fin n) (Fin n) k}
end Small
section Near
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
local notation "ι" => Formalism.UG.inclE (F := F) (FiniteAdeleRing (𝓞 F) F)
def dep (P : HeightOneSpectrum (𝓞 E)) (c : ℕ) : WithZero (Multiplicative ℤ) := P.valuation E ((qOf P : E) ^ c)
def locM (P : HeightOneSpectrum (𝓞 E)) (x : GL (Fin n) (AfE F E)) : Matrix (Fin n) (Fin n) (P.adicCompletion E) :=
  (x : Matrix (Fin n) (Fin n) (AfE F E)).map (adAt F P)
def ratM (P : HeightOneSpectrum (𝓞 E)) (f : Sp E n ≃ₗ[E] Sp E n) : Matrix (Fin n) (Fin n) (P.adicCompletion E) :=
  (mat f).map (algebraMap E (P.adicCompletion E))
variable {P : HeightOneSpectrum (𝓞 E)}
variable [StarRing E]
variable [NeZero n] {ST SG Q : Finset (HeightOneSpectrum (𝓞 E))}
structure Near (c : ℕ) (x : GL (Fin n) (AfE F E)) (p : DecoF E n ST SG Q) : Prop where
  deco : decoRaw ST SG x = p.deco.1
  fr : ∀ P : Q, Sm Valued.v (dep P.1 c) (locM P.1 x⁻¹ * ratM P.1 (p.fr P) - 1)
variable (hc : CMData F E) {c : ℕ}
def CongOne (a : 𝓞 E) (k : GL (Fin n) (AfE F E)) : Prop :=
  ∀ i j, ι (algebraMap (𝓞 E) E a)⁻¹ * ((k : Matrix (Fin n) (Fin n) (AfE F E)) i j - (1 : Matrix (Fin n) (Fin n) (AfE F E)) i j) ∈
    Formalism.L2.Herm.intAf F E
variable (ST SG Q) in

def ptOf (c : ℕ) (x : GL (Fin n) (AfE F E)) : DecoF E n ST SG Q := Classical.epsilon (Near c x)
end Near
end GlobalTheory.Mem.ColAd
end


