-- Prove2me | solution 1 for JwsAlgKey.accepts_supported
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-19T02:38:47.257594+00:00
-- url     : https://prove2.me/submissions/11af8c09-1ca3-4472-aecf-19d00bb9e4b8

import Mathlib
import Definitions.hex_9e.hex_c6.Def_JwsAlgKey

namespace JwsAlgKey

theorem aux_main_accepts_supported {Alg KeyId : Type} (cfg : Config Alg KeyId)
    (op : Alg → KeyRec Alg KeyId → Prop) (alg : Alg) (kid : KeyId)
    (h : accepts cfg op alg kid) : alg ∈ cfg.supported := by
  exact h.1

end JwsAlgKey

open JwsAlgKey

theorem solution {Alg KeyId : Type} (cfg : Config Alg KeyId)
    (op : Alg → KeyRec Alg KeyId → Prop) (alg : Alg) (kid : KeyId)
    (h : accepts cfg op alg kid) : alg ∈ cfg.supported :=
  JwsAlgKey.aux_main_accepts_supported cfg op alg kid h
