-- Prove2me | Definitions.hex_8b.hex_30.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InclMulInvMul
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InclMulInvMul
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-10T09:51:42.657633+00:00
-- url     : https://prove2.me/theorems/8b30530f-630c-53b0-aa81-f3ed98de4244
-- title:
--   Incl Mul Inv Mul
-- statement:
--   Definitions and structural lemmas for Incl Mul Inv Mul, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/InclMulInvMul.lean

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_77.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FunKilled
import Definitions.hex_11.hex_47.Def_Formalism_LocalToGlobal_Columns_RecLevelStep
import Definitions.hex_95.hex_93.Def_Formalism_LocalToGlobal_Columns_LevPackFrLat
import Definitions.hex_5c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnSpacesStandardInFrameCoords
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_62.hex_01.Thm_Formalism_L2_Col_CoordAt_comp
import Theorems.hex_31.hex_2b.Thm_Formalism_L2_Col_rll_sigV_mem
import Theorems.hex_eb.hex_6f.Thm_GlobalTheory_IsSymplecticBasisOfType_swap
import Theorems.hex_9f.hex_b1.Thm_GlobalTheory_IsSymplecticBasis_swap
import Theorems.hex_90.hex_96.Thm_GlobalTheory_IsSymplecticFamily_swap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
open scoped TensorProduct
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.Mem.Col2.Reside
section Grp
end Grp
section Loc
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable (hc : Formalism.BasicNotions.CMData F E) (n : ℕ) [NeZero n] {ST : Finset (Pl E)} {π : 𝓞 E} (v : HeightOneSpectrum (𝓞 F))
local notation "Rv" => E ⊗[F] v.adicCompletion F
local notation "ιv" => inclE (F := F) (E := E) (v.adicCompletion F)
local notation "𝒪v" => Formalism.BasicNotions.intV E v
local notation "pE" => algebraMap (𝓞 E) E π
variable (h : BasePi ST π)
include h
variable {M : Type} [AddCommGroup M] [Module (Formalism.BasicNotions.intV E v) M] (fT : baseDualV hc n ST v →ₗ[Formalism.BasicNotions.intV E v] M)
  (hL : ∀ x : baseDualV hc n ST v, x.1 ∈ latS (F := F) (v.adicCompletion F) (Formalism.BasicNotions.intV E v) (baseLb E n ST) → fT x = 0)
include hL
omit hL
def psiC (P : Pl E) : baseDualV hc n ST v →+ kP P :=
  (rll_rho v P).comp (AddMonoidHom.mk' (fun x : baseDualV hc n ST v =>
    (⟨sigR hc.sig (v.adicCompletion F) (ιv (star pE) * x.1 (lastIdx n)), rll_sigV_mem hc v (rll_last_mem hc n v h x)⟩ : 𝒪v))
    (fun a b => Subtype.ext (by
      show sigR hc.sig (v.adicCompletion F) (ιv (star pE) * (a.1 (lastIdx n) + b.1 (lastIdx n))) = _
      rw [mul_add, map_add]
      rfl)))
include hL
end Loc
section Stab
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable (hc : Formalism.BasicNotions.CMData F E) (n : ℕ) [NeZero n] {ST : Finset (Pl E)} {π : 𝓞 E} (v : HeightOneSpectrum (𝓞 F))
local notation "Rv" => E ⊗[F] v.adicCompletion F
local notation "ιv" => inclE (F := F) (E := E) (v.adicCompletion F)
local notation "𝒪v" => Formalism.BasicNotions.intV E v
local notation "pE" => algebraMap (𝓞 E) E π
variable (h : BasePi ST π)
include h
variable {M : Type} [AddCommGroup M] [Module (Formalism.BasicNotions.intV E v) M] (fT : baseDualV hc n ST v →ₗ[Formalism.BasicNotions.intV E v] M)
  (hL : ∀ x : baseDualV hc n ST v, x.1 ∈ latS (F := F) (v.adicCompletion F) (Formalism.BasicNotions.intV E v) (baseLb E n ST) → fT x = 0)
include hL
end Stab
section Swap
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {T f : ℕ} {bad : Set (HeightOneSpectrum (𝓞 F))}
abbrev dualV (S : StepLevel F E σ J T f bad) (v : HeightOneSpectrum (𝓞 F)) :
    Submodule (Formalism.BasicNotions.intV E v) (Fin n → E ⊗[F] v.adicCompletion F) :=
  latS (F := F) (v.adicCompletion F) (Formalism.BasicNotions.intV E v)
    (Submodule.span (𝓞 E) (Formalism.BasicNotions.dualSet (σ : E →+* E) J S.Lb))
abbrev subK (S : StepLevel F E σ J T f bad) (Kr : Submodule (𝓞 E) (Fin n → E)) (v : HeightOneSpectrum (𝓞 F)) :
    Submodule (Formalism.BasicNotions.intV E v) (dualV S v) :=
  (latS (F := F) (v.adicCompletion F) (Formalism.BasicNotions.intV E v) Kr).comap (dualV S v).subtype
structure SwapLaws (S : StepLevel F E σ J T f bad) (Kr : Submodule (𝓞 E) (Fin n → E)) : Prop where
  ne : ∀ v (_ : (T : 𝓞 F) ∈ v.asIdeal), (subK S Kr v).mkQ ≠ 0
  tor : ∀ v (_ : (T : 𝓞 F) ∈ v.asIdeal) x, (subK S Kr v).mkQ ((T : Formalism.BasicNotions.intV E v) • x) = 0
  card : ∀ v (_ : (T : 𝓞 F) ∈ v.asIdeal), Nat.card (dualV S v ⧸ subK S Kr v) = T
  lat : ∀ v (_ : (T : 𝓞 F) ∈ v.asIdeal) (x : dualV S v), x.1 ∈ latS (F := F) (v.adicCompletion F) (Formalism.BasicNotions.intV E v) S.Lb →
    (subK S Kr v).mkQ x = 0
  stab : ∀ v (_ : (T : 𝓞 F) ∈ v.asIdeal), S.Uloc v = levelVL σ J v S.Lb ⊓ stabFun _ (subK S Kr v).mkQ
def swap (S : StepLevel F E σ J T f bad) (Kr : Submodule (𝓞 E) (Fin n → E)) (hl : SwapLaws S Kr) :
    StepLevel F E σ J T f bad :=
  { S with
    fM := fun v _ => dualV S v ⧸ subK S Kr v
    fM_acg := fun _ _ => inferInstance
    fM_mod := fun _ _ => inferInstance
    fT := fun v _ => (subK S Kr v).mkQ
    fT_ne := hl.ne
    fT_T := hl.tor
    fM_card := hl.card
    fT_L := hl.lat
    UlocAlt := hl.stab }
end Swap
end GlobalTheory.Mem.Col2.Reside
end


