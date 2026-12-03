-- Prove2me | Definitions.hex_63.hex_5a.Def_Formalism_LocalToGlobal_Columns_RecLevelCls
-- name    : Formalism_LocalToGlobal_Columns_RecLevelCls
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T08:10:25.915359+00:00
-- url     : https://prove2.me/theorems/635ada69-982c-556c-bb59-b7d794b62b47
-- title:
--   Rec Level Cls
-- statement:
--   Definitions and structural lemmas for Rec Level Cls, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RecLevelCls.lean

import Definitions.hex_86.hex_c4.Def_Formalism_LocalToGlobal_Columns_RecLevel
import Definitions.hex_b8.hex_35.Def_Formalism_LocalToGlobal_Columns_CoefColLemmas
import Theorems.hex_71.hex_7b.Thm_Formalism_L2_DIV_ratEl_surjective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
noncomputable section
namespace Formalism.L2.Col
open Formalism.L2.DIV (Pl kP St redAt redFn)
section Cls
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable (hc : Formalism.BasicNotions.CMData F E) (n : ℕ) [NeZero n] (ST SG : Finset (Pl E)) (H : Subgroup (GLG E n SG))
theorem rlc_decoOf_val {x : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)} (hx : x ∈ UAd hc n) :
    (decoOf ST SG x).1 = decoRaw ST SG x := by
  unfold decoOf
  rw [dif_pos (decorated_lattice_exists hc n ST SG x hx)]
theorem rlc_smul_val (a : UF E n × H) (d : DecoSet E n ST SG) :
    (a • d).1 = d.1.act a.1.1 (a.2 : GLG E n SG) := rfl
theorem rlc_decoOf_sm (γ : URat hc n) (k : levU hc n ST SG H) (x : UAd hc n) :
    decoOf ST SG (Formalism.UG.bc (iA F E) (γ : GL (Fin n) E) * (x : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) *
        (k : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F))⁻¹) =
      ((ratHom hc n γ, levRed hc n ST SG H k) : UF E n × H) • decoOf ST SG (x : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) := by
  have hk : (k : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) ∈ J0 hc n ST := unipotentLevel_le_mirabolicLevel hc n ST SG H k.2
  have hm : Formalism.UG.bc (iA F E) (γ : GL (Fin n) E) * (x : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) *
      (k : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F))⁻¹ ∈ UAd hc n :=
    (rawSm hc n ST γ ⟨k.1, hk⟩ x).2
  apply Subtype.ext
  rw [rlc_decoOf_val hc n ST SG hm, rlc_smul_val, rlc_decoOf_val hc n ST SG x.2]
  exact decoRaw_rawSm hc ST SG γ ⟨k.1, hk⟩ x
def adToCls : AdCl hc n ST SG H → DecoCl n ST SG H :=
  Quotient.lift (fun x : UAd hc n => decoCls n ST SG H (decoOf ST SG (x : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)))) (by
    intro a b hab
    obtain ⟨h, hh, k, hk, e⟩ := DoubleCoset.rel_iff.1 hab
    obtain ⟨γ, hγ⟩ := Formalism.L2.DIV.ratEl_surjective (⟨h, hh⟩ : Formalism.L2.DIV.UQ hc (1 : Matrix (Fin n) (Fin n) E))
    have hk' : (k : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F))⁻¹ ∈ levU hc n ST SG H :=
      Subgroup.inv_mem _ (Subgroup.mem_subgroupOf.1 hk)
    have hh' : (h : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) = Formalism.UG.bc (iA F E) (γ : GL (Fin n) E) :=
      (congrArg (fun z : Formalism.L2.DIV.UQ hc (1 : Matrix (Fin n) (Fin n) E) =>
        ((z : UAd hc n) : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F))) hγ).symm
    have e' : (b : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) = Formalism.UG.bc (iA F E) (γ : GL (Fin n) E) *
        (a : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) *
        (((⟨_, hk'⟩ : levU hc n ST SG H) : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)))⁻¹ := by
      rw [e, Subgroup.coe_mul, Subgroup.coe_mul, hh', inv_inv]
    show decoCls n ST SG H _ = decoCls n ST SG H _
    rw [e', rlc_decoOf_sm]
    exact (Quotient.sound (MulAction.orbitRel_apply.2 ⟨_, rfl⟩)).symm)
end Cls
section Base
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable (hc : Formalism.BasicNotions.CMData F E) (n : ℕ) [NeZero n] (ST SG : Finset (Pl E))
end Base
section Hat
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable (hc : Formalism.BasicNotions.CMData F E) (n : ℕ) [NeZero n] (ST SG : Finset (Pl E))
def rlc_I (ST : Finset (Pl E)) : Ideal (𝓞 E) := ST.inf fun P => P.asIdeal
end Hat
section Fin
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable (hc : Formalism.BasicNotions.CMData F E) (n : ℕ) [NeZero n] (ST SG : Finset (Pl E)) (H : Subgroup (GLG E n SG))
end Fin
section AtPrimes
variable {X : Fields} {Pr : Primes X} (hc : Formalism.BasicNotions.CMData X.F X.E) (n : ℕ) [NeZero n]
end AtPrimes
end Formalism.L2.Col


