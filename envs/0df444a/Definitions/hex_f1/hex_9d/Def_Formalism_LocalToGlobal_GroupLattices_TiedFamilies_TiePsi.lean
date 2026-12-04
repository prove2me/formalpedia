-- Prove2me | Definitions.hex_f1.hex_9d.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_TiePsi
-- name    : Formalism_LocalToGlobal_GroupLattices_TiedFamilies_TiePsi
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T15:56:52.73652+00:00
-- url     : https://prove2.me/theorems/f19d7a46-218c-58f6-8683-0911d9c4717f
-- title:
--   Tie Psi
-- statement:
--   Definitions and structural lemmas for Tie Psi, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/TiedFamilies/TiePsi.lean

import Definitions.hex_53.hex_10.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_TiePtRec
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.G
open Formalism.L2.G.Cmp Formalism.BasicNotions Formalism.MainNotions.G Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Gen
variable {R : Ranks} {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    [StarRing E] [Algebra F E] {sp : Spaces R F E} {gp : Fin 2 → ℕ}
    {ι' : Type} [Fintype ι'] {hc : ι' → HCParam R} {C : ColumnChain R ι' hc} {A : ColumnsAtT R C}
    {clsLat : ∀ i, C.cls i → Submodule (𝓞 E) (sp.X i).V}
def PsiTied {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {T f : ℕ} {bad : Set (HeightOneSpectrum (𝓞 F))}
    (S : StepLevel F E σ J T f bad) (L : ColLevel R F E sp gp C A clsLat) (p : ℕ) (hk : R.k = n)
    {LL O Kf : Type} [Field LL] [CommRing O] [Field Kf] [Algebra O Kf] (embLL : LL →+* ℂ) (e : LL →+* Kf)
    (ψ : Formalism.L2.Herm.awayFrom₂ L p →* Oˣ) : Prop :=
  ∀ (a : Formalism.L2.Herm.awayFrom₂ L p) (κ : S.U),
    (∀ v : HeightOneSpectrum (𝓞 F), ((p : ℕ) : 𝓞 F) ∈ v.asIdeal → bc (prV (E := E) v) κ.1 = 1) →
    (∀ w : HeightOneSpectrum (𝓞 F), ((p : ℕ) : 𝓞 F) ∉ w.asIdeal →
      bc (prV (E := E) w) κ.1 = bc (prV (E := E) w) (reGL hk _ a.1)) →
    ∃ r : LL, embLL r = (S.chi κ : ℂ) ∧ algebraMap O Kf ((ψ a : Oˣ) : O) * e r = 1
end Gen
variable {D : D7} (X : Formalism.L2.Herm.Herm0 D)
end Formalism.L2.G


