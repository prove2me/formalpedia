-- Prove2me | Definitions.hex_20.hex_b1.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverEta
-- name    : Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverEta
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T03:55:32.507197+00:00
-- url     : https://prove2.me/theorems/20b1b16b-a973-4673-ac75-7010a930479a
-- title:
--   Cover Eta
-- statement:
--   Definitions and structural lemmas for Cover Eta, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/CoverEta.lean

import Definitions.hex_36.hex_6c.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverThm
import Definitions.hex_f4.hex_0d.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverLen
import Theorems.hex_e9.hex_cf.Thm_Formalism_BasicNotions_Loc_GoodCoef_good
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Module Module.End
namespace Formalism.L2.NCov
section Eig
variable {O K V : Type} [CommRing O] [Field K] [Algebra O K]
  [AddCommGroup V] [Module K V] [Module O V] [IsScalarTower O K V]
def E (T : Subalgebra O (End K V)) (ψ : T →ₐ[O] O) : Submodule K V :=
  ⨅ t : T, (t : End K V).eigenspace (pt ψ t)
def eSum (T : Subalgebra O (End K V)) (Y : Set (T →ₐ[O] O)) : Submodule K V :=
  ⨆ ψ ∈ Y, E T ψ
variable [IsLocalRing O]
def latPart (T : Subalgebra O (End K V)) (Λ : Submodule O V) (𝔪 : Ideal T) : Submodule O V :=
  (part T 𝔪).restrictScalars O ⊓ (Λ ⊔ (off T 𝔪).restrictScalars O)
def etaAt (T : Subalgebra O (End K V)) (Λ : Submodule O V) (G : Set (T →ₐ[O] O)) (l : ℕ) (𝔪 : Ideal T) : ℚ :=
  let L := latPart T Λ 𝔪
  let good := (eSum T {ψ | ψ ∈ G ∧ cls ψ = 𝔪}).restrictScalars O
  let bad := (eSum T {ψ | ψ ∉ G ∧ cls ψ = 𝔪}).restrictScalars O
  let up := good ⊓ (L ⊔ bad)
  let low := L ⊓ good
  lenUnit (O := O) l (↥up ⧸ low.comap up.subtype)
end Eig
end Formalism.L2.NCov
namespace Formalism.L2
variable {D : D7} {M : MtFam D}
def latC (B : NLocBase D M) (j : ℕ) (w : D.what₂.places.Pl) : Submodule (B.Oc j w) (B.V j w) :=
  Submodule.span (B.Oc j w)
    (B.iV j w '' {x | D.what₂.jMt (D.what₂.muTw w) j x ∈ (D.what₂.MtLat (D.what₂.muTw w) j).gen})
def etaC (B : NLocBase D M) (j : ℕ) (w : D.what₂.places.Pl) (G : Set (heckeAlg B j w →ₐ[B.Oc j w] B.Oc j w)) : ℚ :=
  ∑ᶠ 𝔪 ∈ {𝔪 : Ideal (heckeAlg B j w) | 𝔪.IsMaximal},
    NCov.etaAt (heckeAlg B j w) (latC B j w) G (D.what₂.places.resChar w) 𝔪
end Formalism.L2
namespace Formalism.L2
variable {D : D7} {M : MtFam D}
def PsiAct (T : NormalizedLocalCompatibility D M) : Prop :=
  ∀ j w i (h : i ∈ D.nd.locs j w) (v : PlE D.host) (k : ℕ),
    GenAt D (D.what₂.places.resChar w) (T.B.Qc j w) v k →
    ∀ z, T.Psi j w i h (((D.nd.act i (D.nd.hT i v k)).baseChange (FractionRing (D.nd.O i))) z) =
      T.B.hK j w v k (T.Psi j w i h z)
end Formalism.L2
namespace Formalism.L2
variable {D : D7} {M : MtFam D}
def psiO (T : NormalizedLocalCompatibility D M) {j : ℕ} {w : D.what₂.places.Pl} {i : D.nd.Loc} (h : i ∈ D.nd.locs j w) :
    TensorProduct (D.nd.O i) (FractionRing (D.nd.O i)) (D.nd.Mt i) →ₛₗ[(T.phO j w i h : D.nd.O i →+* T.B.Oc j w)]
      T.B.V j w where
  toFun := T.Psi j w i h
  map_add' := map_add _
  map_smul' c z := by
    rw [← algebraMap_smul (FractionRing (D.nd.O i)) c z, LinearMap.map_smulₛₗ]
    change (T.phK j w i h) (algebraMap _ _ c) • _ = _
    rw [T.phK_alg, algebraMap_smul]
    rfl
end Formalism.L2
namespace Formalism.L2
variable {D : D7} {M : MtFam D}
end Formalism.L2
namespace Formalism.L2
variable {D : D7} {M : MtFam D}
def goodPts (T : NormalizedLocalCompatibility D M) (j : ℕ) (w : D.what₂.places.Pl) :
    Set (heckeAlg T.B j w →ₐ[T.B.Oc j w] T.B.Oc j w) :=
  {ψ | ∃ i, ∃ h : i ∈ D.nd.locs j w, ∃ x ∈ D.nd.Zgood i, (T.ptX j w i h x).1 = ψ}
end Formalism.L2
namespace Formalism.L2.NCov
variable {O K V : Type} [CommRing O] [Field K] [Algebra O K]
  [AddCommGroup V] [Module K V] [Module O V] [IsScalarTower O K V] [IsLocalRing O]
variable {S : Set (End K V)}
end Formalism.L2.NCov


