-- Prove2me | Definitions.hex_b5.hex_b0.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_EqOneOfPh
-- name    : Formalism_LocalToGlobal_GroupLattices_TiedFamilies_EqOneOfPh
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T15:18:52.094264+00:00
-- url     : https://prove2.me/theorems/b5b06a20-14da-54c9-8dfe-29189b0fc66e
-- title:
--   Eq One Of Ph
-- statement:
--   Definitions and structural lemmas for Eq One Of Ph, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/TiedFamilies/EqOneOfPh.lean

import Definitions.hex_cd.hex_a9.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_NatActRVtupR
import Definitions.hex_a7.hex_91.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_FramesTr
import Definitions.hex_7f.hex_4a.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_CastGLSymmApply
import Definitions.hex_21.hex_3f.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_JPMemAwayP
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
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
open Formalism.L2.G.Cmp Formalism.MainNotions.G Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Matrix
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {T f : ℕ} {bad : Set (HeightOneSpectrum (𝓞 F))}
  {p : ℕ} {G : GAtP p}
structure LocGood (σ : E →ₐ[F] E) (J : Matrix (Fin n) (Fin n) E) (A : LocAt F E n G) : Prop where
  herm : IsHerm (σ : E →+* E) J
  det : IsUnit J.det
  sig : ∀ v x, A.spl v (sigR σ ((A.pl v).1.adicCompletion F) x) = swapR _ (A.spl v x)
  yG_mem : ∀ i, A.yG i ∈ UPts σ J (FiniteAdeleRing (𝓞 F) F)
  yG_p : ∀ i v, bc (prV (E := E) (A.pl v).1) (A.yG i) = 1
namespace LocGood
variable {A : LocAt F E n G} (H : LocGood σ J A)
theorem pl_inj (A : LocAt F E n G) : Function.Injective fun v => (A.pl v).1 :=
  fun _ _ h => A.pl.injective (Subtype.ext h)
def uGL (v : Fin G.P.nV) : UPts σ J ((A.pl v).1.adicCompletion F) ≃* GL (Fin n) ((A.pl v).1.adicCompletion F) :=
  locGL σ J H.herm H.det _ (A.spl v) (H.sig v)
def sec (X : ∀ v : Fin G.P.nV, GL (Fin n) ((A.pl v).1.adicCompletion F)) : UPts σ J (FiniteAdeleRing (𝓞 F) F) :=
  secAll F E σ J (fun v => (A.pl v).1) (pl_inj A) fun v => (H.uGL v).symm (X v)
def ff (A : LocAt F E n G) (a : GL (Fin n) (E ⊗[F] FiniteAdeleRing (𝓞 F) F)) :
    ∀ v : Fin G.P.nV, GL (Fin n) ((A.pl v).1.adicCompletion F) :=
  fun v => bc (A.ph v) (bc (prV (E := E) (A.pl v).1) a)
end LocGood
variable {cls : Type} {A : LocAt F E n G}
end Formalism.L2.G


