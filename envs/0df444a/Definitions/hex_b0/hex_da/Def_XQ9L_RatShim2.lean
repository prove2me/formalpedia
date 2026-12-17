-- Prove2me | Definitions.hex_b0.hex_da.Def_XQ9L_RatShim2
-- name    : XQ9L_RatShim2
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-17T16:22:59.83853+00:00
-- url     : https://prove2.me/theorems/b0daefa9-ff3e-5626-b765-a4e07c9f690d

import Definitions.hex_b9.hex_95.Def_XQ9H00R
import Definitions.hex_d9.hex_84.Def_YuQ9_E702

/-!
# `XQ9L_RatShim`: restore upstream name resolution for the rational helpers

On the platform the bundle `Definitions.Def_YuQ9_E703` contributes `YuQ9.Cert.qLe`,
`YuQ9.Cert.qAdd`, ... over the `QInt` type, and `YuQ9.Cert` is an ANCESTOR of the
namespaces `YuQ9.Cert.FourierSound` and `YuQ9.Cert.Base97Sound`.  Lean resolves an
unqualified name against the enclosing-namespace chain BEFORE the opened namespaces,
so those `YuQ9.Cert.*` declarations shadow the `YuQ9.Cert.FourierEval.*` (QPair) and
`YuQ9.Cert.Base97Eval.*` (RatPair) versions that the upstream files used.  The
platform error is exactly

    Application type mismatch: The argument a has type QPair
    but is expected to have type QInt
    in the application qLe a

Each alias below re-declares the name in the namespace that shadows it, so the
enclosing-namespace chain resolves to the upstream declaration again.

-/
namespace YuQ9.Cert.FourierSound
def qAdd := YuQ9.Cert.FourierEval.qAdd
def qDiv := YuQ9.Cert.FourierEval.qDiv
def qEq := YuQ9.Cert.FourierEval.qEq
def qLe := YuQ9.Cert.FourierEval.qLe
def qLt := YuQ9.Cert.FourierEval.qLt
def qMul := YuQ9.Cert.FourierEval.qMul
def qNeg := YuQ9.Cert.FourierEval.qNeg
def qSub := YuQ9.Cert.FourierEval.qSub
end YuQ9.Cert.FourierSound

namespace YuQ9.Cert.Base97Sound
def qAdd := YuQ9.Cert.Base97Eval.qAdd
def qEq := YuQ9.Cert.Base97Eval.qEq
def qLe := YuQ9.Cert.Base97Eval.qLe
def qLt := YuQ9.Cert.Base97Eval.qLt
def qMul := YuQ9.Cert.Base97Eval.qMul
def qNeg := YuQ9.Cert.Base97Eval.qNeg
def qSub := YuQ9.Cert.Base97Eval.qSub
end YuQ9.Cert.Base97Sound


