-- Prove2me | Definitions.hex_bc.hex_f7.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCountGenIn
-- name    : Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCountGenIn
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T07:52:38.816169+00:00
-- url     : https://prove2.me/theorems/bcf76f92-f8b6-5a8b-be0d-8f31b3ab56e2
-- title:
--   Class Count Gen In
-- statement:
--   Definitions and structural lemmas for Class Count Gen In, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/ClassCountGenIn.lean

import Mathlib
import Definitions.hex_1c.hex_5e.Def_Formalism_SatakeDualWeyl_StatementC
import Definitions.hex_b3.hex_c0.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Levelv
import Definitions.hex_04.hex_38.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Levelaf
import Definitions.hex_26.hex_81.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsApprox
import Definitions.hex_1d.hex_42.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_InclusionInjective
import Definitions.hex_c5.hex_de.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCountConv
import Theorems.hex_d8.hex_4a.Thm_Formalism_FrobeniusOrbits_Cond_fix

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section WacPartAbs
open Matrix
namespace Formalism.MainNotions.Gaps.CC.WA
open Formalism.UG
section WacAbs
variable {A : Type} [CommRing A] {n : Type} [Fintype n] [DecidableEq n]
def WacSm (S : Subring A) (c : A) (N : Matrix n n A) : Prop := ∀ i j, ∃ s ∈ S, N i j = c * s
end WacAbs
section WacCayley
variable {E A O : Type} [Field E] [CommRing A] [CommRing O] [IsDomain O]
  {n : Type} [Fintype n] [DecidableEq n]
structure WacCtx (ι : E →+* A) (σ : E →+* E) (τ : A →+* A) (S : Subring A) (d : O →+* E) : Prop where
  comm : ∀ e, τ (ι e) = ι (σ e)
  fix : ∀ r, σ (d r) = d r
  dS : ∀ r, ι (d r) ∈ S
  tS : ∀ s ∈ S, τ s ∈ S
  den : ∀ a : A, ∃ r : O, r ≠ 0 ∧ ι (d r) * a ∈ S
  dense : ∀ (a : A) (r : O), r ≠ 0 → ∃ e : E, ∃ s ∈ S, a - ι e = ι (d r) * s
  jac : ∃ w : O, w ≠ 0 ∧ ∀ s ∈ S, ∃ t ∈ S, (1 + ι (d w) * s) * t = 1
  ss : ∀ e, σ (σ e) = e
  two : (2 : E) ≠ 0
  nontriv : Nontrivial A
variable {ι : E →+* A} {σ : E →+* E} {τ : A →+* A} {S : Subring A} {d : O →+* E}
end WacCayley
end Formalism.MainNotions.Gaps.CC.WA
end WacPartAbs
noncomputable section WacPartSc
open Matrix TensorProduct NumberField IsDedekindDomain
namespace Formalism.MainNotions.Gaps.CC.WA
open Formalism.UG
end Formalism.MainNotions.Gaps.CC.WA
end WacPartSc
noncomputable section WacPartNt
open Matrix TensorProduct NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
namespace Formalism.MainNotions.Gaps.CC.WA
open Formalism.UG Formalism.UG.P
section WaNt
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (v : HeightOneSpectrum (𝓞 F))
def wacF (E : Type) [Field E] [NumberField E] [Algebra F E] :
    v.adicCompletionIntegers F →+* E ⊗[F] v.adicCompletion F :=
  (Algebra.TensorProduct.includeRight : v.adicCompletion F →ₐ[F] E ⊗[F] v.adicCompletion F).toRingHom.comp
    (v.adicCompletionIntegers F).subtype
def wacFS (E : Type) [Field E] [NumberField E] [Algebra F E] :
    v.adicCompletionIntegers F →+* tensInt (F := F) (v.adicCompletion F) (intOE E)
      (v.adicCompletionIntegers F).toSubring :=
  (wacF v E).codRestrict _ (fun y => Subring.subset_closure (Or.inr ⟨⟨y.1, y.2⟩, rfl⟩))
end WaNt
end Formalism.MainNotions.Gaps.CC.WA
end WacPartNt
noncomputable section WacPartTop
open Matrix TensorProduct NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
namespace Formalism.MainNotions.Gaps.CC.WA
open Formalism.UG Formalism.UG.P
section WacTop
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {n : Type} [Fintype n] [DecidableEq n]
end WacTop
end Formalism.MainNotions.Gaps.CC.WA
end WacPartTop
noncomputable section WacPartFinal
open Matrix TensorProduct NumberField IsDedekindDomain
namespace Formalism.MainNotions.Gaps.CC.WA
open Formalism.UG Formalism.MainNotions.Gaps.CC
end Formalism.MainNotions.Gaps.CC.WA
end WacPartFinal


